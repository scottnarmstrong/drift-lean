/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.LogTest
public import IsotropicDrift.Foundations.Truncation.WeightedNorm
public import Mathlib.Analysis.Matrix.MeasurableSpace
import IsotropicDrift.Foundations.HarnackCore.PairingEnergy
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import PDEFoundation.Measure.LpPower
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Logarithmic energy on the cutoff plateau

The energy estimate in Section 9.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open Truncation

/-- The reciprocal test controls the energy of the logarithm on any measurable
plateau of the cutoff, as in Section 9. -/
theorem exists_log_energy_le {d : ℕ} {U V : Set (Vec d)}
    (hU : IsOpen U) (hfin : volume U ≠ ⊤) (hV : MeasurableSet V) (hVU : V ⊆ U) (u : H1Function U)
    {A : Vec d → Mat d} {b : Vec d → Vec d}
    (hA : AEMeasurable A (volume.restrict U)) (hb : AEMeasurable b (volume.restrict U))
    (hb₂ : MemLp (fun x => fluxMagnitude (A x) (b x)) 2 (volume.restrict U))
    {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hEll : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v))
    (hbound : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      vecEuclideanNorm (matVecMul (A x) v) ≤ M * vecEuclideanNorm v)
    (hflux : MemVectorL2On U (fun x => matVecMul (A x).transpose (u.grad x) + u.toFun x • b x))
    (hsol : ∀ φ : WeakTestFunction U,
      ∫ x in U, vecDot (matVecMul (A x).transpose (u.grad x) + u.toFun x • b x) (φ.grad x) = 0)
    {a : ℝ} (ha : 0 < a) (hlow : ∀ᵐ x ∂volume.restrict U, a < u.toFun x)
    {ζ : Vec d → ℝ} {L : ℝ} (hζ : EucLip L ζ) (hL : 0 ≤ L)
    (hζb : ∀ x, |ζ x| ≤ 1) (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U)
    (hone : EqOn ζ (fun _ => 1) V)
    (hExt : ∀ᵐ x ∂volume.restrict U, classicalGradient ζ x ≠ 0 →
      (∀ v : Vec d, (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v)) ∧
      (∀ v : Vec d, vecEuclideanNorm (matVecMul (A x) v) ≤ 2 * vecEuclideanNorm v)) :
    ∃ l : H1Function U, l.toFun =ᵐ[volume.restrict U] (fun x => Real.log (u.toFun x)) ∧
      (∫ x in V, vecDot (l.grad x) (matVecMul (symmPart (A x)) (l.grad x))) ≤
        256 * (L ^ 2 * volume.real U +
          (eLpNorm (fun x => fluxMagnitude (A x) (b x)) 2 (volume.restrict U)).toReal ^ 2) := by
  obtain ⟨l, hl, _, htest⟩ := exists_log_test_identity hU hfin u hflux hsol ha hlow
    hζ hL hζb hζc hζU
  let μ := volume.restrict U
  let w := classicalGradient ζ
  let v := l.grad
  let F := fun x => fluxMagnitude (A x) (b x)
  let I := fun x => |ζ x| * formMagnitude (symmPart (A x)) (v x)
  let P := fun x => vecEuclideanNorm (w x)
  let J := fun x => |ζ x| * F x
  have hlm : AEStronglyMeasurable v μ := (memLp_pi_iff.mpr l.gradMemL2).aestronglyMeasurable
  have hwm : AEStronglyMeasurable w μ :=
    (aemeasurable_pi_iff.mpr fun i =>
      ((EucLip.aestronglyMeasurable_partialDeriv i).mono_measure Measure.restrict_le_self).aemeasurable).aestronglyMeasurable
  have hζm : AEStronglyMeasurable ζ μ := (hζ.continuous hL).aestronglyMeasurable
  have mul_mem {f : Vec d → ℝ} (hf : MemLp f 2 μ) : MemLp (fun x => |ζ x| * f x) 2 μ := by
    refine hf.mono ((continuous_abs.comp_aestronglyMeasurable hζm).mul hf.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs |ζ x|, abs_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hζb x)
  have hform := memLp_formMagnitude hM hA hlm l.gradMemL2.memLp_vecEuclideanNorm
    (hbound.mono fun x hx => hx (v x))
  have hI : MemLp I 2 μ := mul_mem hform
  have hJ : MemLp J 2 μ := mul_mem hb₂
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have hPbound : ∀ᵐ x ∂μ, P x ≤ L :=
    (ae_restrict_of_ae (hζ.ae_differentiableAt hL)).mono fun _ hx =>
      hζ.vecEuclideanNorm_classicalGradient_le hL hx
  have hP : MemLp P 2 μ := (memLp_const L).mono
    (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hwm) (hPbound.mono fun x hx => by
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Real.norm_of_nonneg hL]
      exact hx)
  have hS := hEll.mono fun _ hx => symmPart_posDef hlam hx
  have hExt' : ∀ᵐ x ∂μ, w x ≠ 0 →
      (1 / 2 : ℝ) * vecNormSq (v x) ≤ vecDot (v x) (matVecMul (symmPart (A x)) (v x)) ∧
      vecEuclideanNorm (matVecMul (A x) (w x)) ≤ 2 * vecEuclideanNorm (w x) :=
    hExt.mono fun x hx hw => ⟨(hx hw).1 (v x), (hx hw).2 (w x)⟩
  have htest' : (∫ x, (-1 : ℝ) * (ζ x ^ 2 * vecDot (v x) (matVecMul (symmPart (A x)) (v x))) +
      (2 * 1) * (ζ x * 1 * vecDot (w x) (matVecMul (A x).transpose (v x))) +
      (-1) * (ζ x ^ 2 * 1 * vecDot (b x) (v x)) + 2 * (ζ x * (1 : ℝ) ^ 2 * vecDot (b x) (w x)) ∂μ) = 0 := by
    simpa only [neg_one_mul, mul_one, one_pow, sub_eq_add_neg, add_assoc,
      add_left_comm, add_comm] using htest
  have hIle := cutoff_test_energy_le hA hb hlm.aemeasurable hwm.aemeasurable hζm.aemeasurable
    (aemeasurable_const (b := (1 : ℝ))) (aemeasurable_const (b := (-1 : ℝ)))
    (aemeasurable_const (b := (1 : ℝ))) (aemeasurable_const (b := (-1 : ℝ)))
    hS hExt' (c := 1) (m := 1) (sign := -1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
    (Filter.Eventually.of_forall (by intro x; norm_num))
    (Filter.Eventually.of_forall (by intro x; norm_num))
    hI (by simpa only [abs_one, one_mul] using hP) (by simpa only [mul_one] using hJ) htest'
  have hIle' : (eLpNorm I 2 μ).toReal ^ 2 ≤
      256 * ((eLpNorm P 2 μ).toReal ^ 2 + (eLpNorm J 2 μ).toReal ^ 2) := by
    norm_num at hIle
    exact hIle
  refine ⟨l, hl, ?_⟩
  have hi : (fun x => I x ^ 2) =ᵐ[μ]
      (fun x => ζ x ^ 2 * vecDot (v x) (matVecMul (symmPart (A x)) (v x))) := by
    filter_upwards [hS] with x hs
    have hn : 0 ≤ vecDot (v x) (matVecMul (symmPart (A x)) (v x)) :=
      hs.posSemidef.dotProduct_mulVec_nonneg (v x)
    simp only [I, mul_pow, sq_abs, formMagnitude, Real.sq_sqrt hn]
  have hIV : ∫ x in V, vecDot (v x) (matVecMul (symmPart (A x)) (v x)) ≤ (eLpNorm I 2 μ).toReal ^ 2 := by
    have hh : (fun x => I x ^ 2) =ᵐ[volume.restrict V]
        (fun x => vecDot (v x) (matVecMul (symmPart (A x)) (v x))) := by
      filter_upwards [ae_mono (Measure.restrict_mono_set _ hVU) hi, ae_restrict_mem hV] with x hx hxV
      rw [hx, hone hxV, one_pow, one_mul]
    rw [← integral_congr_ae hh, PDE.toReal_eLpNorm_two_sq_eq_integral_sq hI]
    exact setIntegral_mono_set hI.integrable_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hVU)
  have hp : (eLpNorm P 2 μ).toReal ^ 2 ≤ L ^ 2 * volume.real U := by
    rw [PDE.toReal_eLpNorm_two_sq_eq_integral_sq hP]
    refine (integral_mono_ae hP.integrable_sq (integrable_const (L ^ 2))
      (hPbound.mono fun _ hx => pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) hx 2)).trans_eq ?_
    rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
  have hj : (eLpNorm J 2 μ).toReal ≤ (eLpNorm F 2 μ).toReal := by
    apply ENNReal.toReal_mono hb₂.eLpNorm_ne_top
    apply eLpNorm_mono_ae hJ.aestronglyMeasurable
    filter_upwards with x
    rw [show J x = |ζ x| * F x by rfl, norm_mul, Real.norm_eq_abs |ζ x|, abs_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hζb x)
  exact hIV.trans (hIle'.trans (by gcongr))

end IsotropicDrift.Foundations.HarnackCore

end
