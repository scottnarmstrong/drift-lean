/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.PowerTest
public import IsotropicDrift.Foundations.Truncation.WeightedNorm
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import Mathlib.Analysis.Matrix.MeasurableSpace
import IsotropicDrift.Foundations.HarnackCore.PairingEnergy
import IsotropicDrift.Foundations.HarnackCore.ProductEnergy
import IsotropicDrift.Foundations.SobolevAdapt.Multiplier
import IsotropicDrift.Foundations.Truncation.CoefficientBounds

/-!
# Caccioppoli estimate for a cutoff power

The energy estimate `e.harnack.cacc` in Section 9.
-/

public section

open PDE PDE.Ch4Infra Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools Truncation RoughDrift

private theorem isNonnegative_gamma_side {t N z : ℝ} (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) :
    let s : ℝ := if t < 1 then -1 else 1
    harnackCt t ≤ s * testGamma0 t N z ∧
    |testGamma0 t N z| ≤ max 1 (harnackCt t) := by
  dsimp only
  obtain ⟨hs, hsize, _, _⟩ := test_gamma_bounds (N := N) (h := z) ht₀ ht₁
  constructor
  · by_cases ht : t < 1
    · have hneg := neg_of_mul_pos_right hs (sub_neg.mpr ht).le
      simpa only [ite_eq_left ht, neg_one_mul, abs_of_neg hneg] using hsize
    · have hpos := pos_of_mul_pos_right hs (sub_nonneg.mpr (le_of_not_gt ht))
      simpa only [ite_eq_right ht, one_mul, abs_of_pos hpos] using hsize
  · unfold testGamma0
    split_ifs
    · have ht : 0 < t ^ 2 := sq_pos_of_ne_zero ht₀
      rw [abs_div, abs_of_pos ht, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      exact le_max_right _ _
    · rw [abs_one]
      exact le_max_left _ _

private theorem absorb_product_energy {X I P J m : ℝ} (hm : 0 ≤ m)
    (hX : X ≤ 2 * I + 4 * P ^ 2) (hI : I ≤ 128 * m * (P ^ 2 + J ^ 2)) :
    X ≤ 260 * ((1 + m) * P ^ 2 + m * J ^ 2) := by
  have hmp := mul_nonneg hm (sq_nonneg P)
  have hmj := mul_nonneg hm (sq_nonneg J)
  linarith only [hX, hI, hmp, hmj, sq_nonneg P]

private theorem gradient_aeMeasurable {d : ℕ} {U : Set (Vec d)} (v : H1Function U) :
    AEMeasurable v.grad (volume.restrict U) :=
  (memLp_pi_iff.mpr v.gradMemL2).aemeasurable

/-- The compact capped power obeys `e.harnack.cacc`, including the cap
gradient and the integrability of the two lower-order factors. -/
theorem exists_cutoff_power_energy_le {d : ℕ} (hd : 3 ≤ d) {U : Set (Vec d)}
    (hU : IsOpen U) (hfin : volume U ≠ ⊤) (u : H1Function U)
    {A : Vec d → Mat d} {b : Vec d → Vec d}
    (hA : AEMeasurable A (volume.restrict U)) (hb : MemDriftLpOn U b)
    {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hEll : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v))
    (hbound : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      vecEuclideanNorm (matVecMul (A x) v) ≤ M * vecEuclideanNorm v)
    (hflux : MemVectorL2On U (fun x => matVecMul (A x).transpose (u.grad x) + u.toFun x • b x))
    (hsol : ∀ φ : WeakTestFunction U,
      ∫ x in U, vecDot (matVecMul (A x).transpose (u.grad x) + u.toFun x • b x) (φ.grad x) = 0)
    {a N t : ℝ} (ha : 0 < a) (haN : a < N) (hlow : ∀ᵐ x ∂volume.restrict U, a < u.toFun x)
    (ht₀ : t ≠ 0) (ht₁ : t ≠ 1)
    {ξ : Vec d → ℝ} {L : ℝ} (hξ : EucLip L ξ) (hL : 0 ≤ L)
    (hξb : ∀ x, |ξ x| ≤ 1) (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ U)
    (hExt : ∀ᵐ x ∂volume.restrict U, classicalGradient ξ x ≠ 0 →
      (∀ v : Vec d, (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v)) ∧
      (∀ v : Vec d, vecEuclideanNorm (matVecMul (A x) v) ≤ 2 * vecEuclideanNorm v)) :
    ∃ Z : H1Function U, ∃ f : H10Function U,
      Z.toFun =ᵐ[volume.restrict U] (fun x => testZ t N (u.toFun x)) ∧
      f.toFun = (fun x => ξ x * Z.toFun x) ∧
      let P := fun x => |Z.toFun x| * vecEuclideanNorm (classicalGradient ξ x)
      let J := fun x => |f.toFun x| * fluxMagnitude (A x) (b x)
      MemLp P 2 (volume.restrict U) ∧ MemLp J 2 (volume.restrict U) ∧
      (∫ x in U, vecDot (f.grad x) (matVecMul (symmPart (A x)) (f.grad x))) ≤
        260 * ((1 + harnackBigM t) * (eLpNorm P 2 (volume.restrict U)).toReal ^ 2 +
          harnackBigM t * (eLpNorm J 2 (volume.restrict U)).toReal ^ 2) := by
  obtain ⟨Z, hZ, htest⟩ := exists_power_test_identity hU hfin u hflux hsol ha haN hlow
    ht₀ hξ hL hξb hξc hξU
  let μ := volume.restrict U
  let f := mulLipH10 hU Z hξ hL hξb hξc hξU
  let w := classicalGradient ξ
  let I := fun x => |ξ x| * formMagnitude (symmPart (A x)) (Z.grad x)
  let P := fun x => |Z.toFun x| * vecEuclideanNorm (w x)
  let J := fun x => |f.toFun x| * fluxMagnitude (A x) (b x)
  have hf : f.toFun = (fun x => ξ x * Z.toFun x) := rfl
  have hfg : f.grad = (fun x => ξ x • Z.grad x + Z.toFun x • w x) := rfl
  have hξm := (hξ.continuous hL).aemeasurable (μ := μ)
  have hwm : AEStronglyMeasurable w μ :=
    (aemeasurable_pi_iff.mpr fun i =>
      ((EucLip.aestronglyMeasurable_partialDeriv i).mono_measure Measure.restrict_le_self).aemeasurable).aestronglyMeasurable
  have hP : MemLp P 2 μ := by
    refine (Z.memL2.norm.const_mul L).mono
      ((Z.memL2.abs.aestronglyMeasurable).mul (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hwm)) ?_
    filter_upwards [ae_restrict_of_ae (hξ.ae_differentiableAt hL)] with x hx
    have hw := hξ.vecEuclideanNorm_classicalGradient_le hL hx
    change ‖|Z.toFun x| * vecEuclideanNorm (w x)‖ ≤ ‖L * ‖Z.toFun x‖‖
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (vecEuclideanNorm_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg hL (norm_nonneg _)), Real.norm_eq_abs, mul_comm L]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have hI0 := memLp_formMagnitude hM hA (gradient_aeMeasurable Z).aestronglyMeasurable
    Z.gradMemL2.memLp_vecEuclideanNorm (hbound.mono fun x hx => hx (Z.grad x))
  have hI : MemLp I 2 μ := by
    refine hI0.mono ((continuous_abs.comp_aestronglyMeasurable hξm.aestronglyMeasurable).mul hI0.aestronglyMeasurable) ?_
    filter_upwards with x
    exact (norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) (by simp [hξb x]))
  have hF := memLp_formMagnitude hM hA (gradient_aeMeasurable f.toH1Function).aestronglyMeasurable
    f.gradMemL2.memLp_vecEuclideanNorm (hbound.mono fun x hx => hx (f.grad x))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have hq : MemLp f.toFun (testExponent d) μ := by
    have hh := SobolevAdapt.memLp_sobolevConjugate_two_of_h10 hd f
    rw [← PDE.sobolevTwoStar_coe_eq_ofReal_sobolevConjugate_two hd] at hh
    exact hh.mono_exponent (testExponent_lt_twoStar hd).le
  have hJ : MemLp J 2 μ := by
    have := holderTriple_drift_test hd
    have hh : MemLp (fun x => fluxMagnitude (A x) (b x) * |f.toFun x|) 2 μ :=
      (memLp_fluxMagnitude hlam hA hb.1 hb.2 hEll).fun_mul hq.abs
    exact (memLp_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)).mp hh
  have hS := hEll.mono fun _ hx => symmPart_posDef hlam hx
  have hExt' : ∀ᵐ x ∂μ, w x ≠ 0 →
      (1 / 2 : ℝ) * vecNormSq (Z.grad x) ≤ vecDot (Z.grad x) (matVecMul (symmPart (A x)) (Z.grad x)) ∧
      vecEuclideanNorm (matVecMul (A x) (w x)) ≤ 2 * vecEuclideanNorm (w x) :=
    hExt.mono fun x hx hw => ⟨(hx hw).1 (Z.grad x), (hx hw).2 (w x)⟩
  have hm : 0 ≤ harnackMt t := by unfold harnackMt; positivity
  have hc : 0 < harnackCt t := by
    unfold harnackCt
    exact div_pos (mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr ht₁))) (sq_pos_of_ne_zero ht₀)
  let s : ℝ := if t < 1 then -1 else 1
  have hs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hset : MeasurableSet {z : ℝ | t < 1 ∨ z < N} := by
    by_cases ht : t < 1
    · simpa only [ht, true_or, Set.ofPred_true] using (MeasurableSet.univ : MeasurableSet (univ : Set ℝ))
    · simp only [ht, false_or]
      exact measurableSet_Iio
  have hγ (c₁ c₂ : ℝ) : Measurable (fun z : ℝ => if t < 1 ∨ z < N then c₁ else c₂) :=
    Measurable.ite hset measurable_const measurable_const
  have hu := u.memL2.aemeasurable
  have hIle := cutoff_test_energy_le hA hb.1.aemeasurable (gradient_aeMeasurable Z) hwm.aemeasurable
    hξm Z.memL2.aemeasurable
    ((hγ (4 * (t - 1) / t ^ 2) 1).comp_aemeasurable hu)
    ((hγ (2 / t) 1).comp_aemeasurable hu)
    ((hγ (2 * (t - 1) / t) 1).comp_aemeasurable hu)
    hS hExt' hc hm hs (Filter.Eventually.of_forall fun _ => isNonnegative_gamma_side ht₀ ht₁)
    (Filter.Eventually.of_forall fun _ => (test_gamma_bounds ht₀ ht₁).2.2) hI hP (by simpa only [J, hf] using hJ) htest
  have hIle' : (eLpNorm I 2 μ).toReal ^ 2 ≤ 128 * harnackBigM t *
      ((eLpNorm P 2 μ).toReal ^ 2 + (eLpNorm J 2 μ).toReal ^ 2) := by
    refine hIle.trans ?_
    simp only [J, hf]
    gcongr
    exact harnack_mt_ct_le_bigM ht₀ ht₁
  have hterm :
      (∫ x in U, vecDot (f.grad x) (matVecMul (symmPart (A x)) (f.grad x))) ≤
        2 * (eLpNorm I 2 μ).toReal ^ 2 + 4 * (eLpNorm P 2 μ).toReal ^ 2 := by
    simp only [hfg]
    exact cutoff_product_energy_le hS (hExt'.mono fun _ hx hw => (hx hw).2) hI hP (by simpa only [hfg] using hF)
  refine ⟨Z, f, hZ, hf, hP, hJ, ?_⟩
  exact absorb_product_energy (by unfold harnackBigM; positivity) hterm hIle'

end IsotropicDrift.Foundations.HarnackCore

end
