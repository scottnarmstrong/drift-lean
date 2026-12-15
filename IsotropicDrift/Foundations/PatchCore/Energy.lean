/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import IsotropicDrift.Foundations.Truncation.WeightedNorm
import IsotropicDrift.Foundations.RoughGradient.Embedding
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.Truncation.ScalarEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Weighted energy of the patch Dirichlet solution

Testing the equation in Section 11 with the solution gives the
energy estimate of Section 11, before replacing the volume of the load set by
the volume of its enclosing ball.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE RoughDrift Truncation

variable {d : ℕ} {U Z : Set (Vec d)} {a : Vec d → Mat d} {μ M lam : ℝ}

private theorem indicator_memVectorL2On (hd : 3 ≤ d) (hZ : MeasurableSet Z)
    [IsFiniteMeasure (volume.restrict U)] {F : Vec d → Vec d}
    (hF : VecMemLp (2 * d : ℕ) Z F) : MemVectorL2On U (vecIndicator Z F) := by
  classical
  intro i
  have hI : MemLp (Z.indicator (fun x => F x i)) (2 * d : ℕ) volume :=
    (memLp_indicator_iff_restrict hZ).mpr (hF i)
  have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  apply ((hI.mono_measure Measure.restrict_le_self).mono_exponent hq).ae_eq
  exact ae_of_all _ fun x => by
    change Z.indicator (fun y => F y i) x = vecIndicator Z F x i
    by_cases hx : x ∈ Z
    · rw [indicator_of_mem hx, vecIndicator, ite_eq_left hx]
    · rw [indicator_of_notMem hx, vecIndicator, ite_eq_right hx, Pi.zero_apply]

/-- The weighted (L^2) energy bound in Section 11 in terms of the
volume of the load set and its coercivity floor. -/
theorem patch_dirichlet_weighted_energy (hd : 3 ≤ d) (hU : volume U ≠ ⊤)
    (hZ : MeasurableSet Z) (hZU : Z ⊆ U) (hμ : 0 < μ)
    (ha : IsBoundedCoercive a U μ M) (hlam : 0 < lam)
    (hfloor : ∀ᵐ x ∂volume.restrict Z, ∀ v : Vec d,
      lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v))
    {F : Vec d → Vec d} (hF : VecMemLp (2 * d : ℕ) Z F)
    (u : H10Function U)
    (hu : IsDirichletSolution U a (vecIndicator Z F) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) u u.grad) :
    (eLpNorm (fun x => formMagnitude (symmPart (a x)) (u.grad x)) 2 (volume.restrict U)).toReal ≤
      ((Real.sqrt lam)⁻¹ * (vecLpNorm (2 * d : ℕ) Z F).toReal) *
        (volume Z).toReal ^ (((d : ℝ) - 1) / (2 * d)) := by
  classical
  let P := ENNReal.ofReal (2 * (d : ℝ))
  have hP : ((2 * d : ℕ) : ℝ≥0∞) = P := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  let W := fun x => formMagnitude (symmPart (a x)) (u.grad x)
  let G := fun x => fluxMagnitude (a x) (F x)
  let J := fun x => -vecDot (vecIndicator Z F x) (u.grad x)
  have hle : volume.restrict Z ≤ volume.restrict U := Measure.restrict_mono_set _ hZU
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  let : IsFiniteMeasure (volume.restrict Z) := isFiniteMeasure_of_le _ hle
  have ham : AEMeasurable a (volume.restrict U) := by
    change AEMeasurable (fun x (i j : Fin d) => a x i j) (volume.restrict U)
    exact aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => (ha.meas i j).aemeasurable
  have hg : MemVectorL2On U u.grad := u.toH1Function.gradMemL2
  have hgm : AEStronglyMeasurable u.grad (volume.restrict U) :=
    (aemeasurable_pi_iff.mpr fun i => (hg i).aemeasurable).aestronglyMeasurable
  have hW : MemLp W 2 (volume.restrict U) := memLp_formMagnitude ha.bound_nonneg ham hgm
    hg.memLp_vecEuclideanNorm (ha.bound.mono fun x hx => hx (u.grad x))
  have hF' : ∀ i, MemLp (fun x => F x i) P (volume.restrict Z) := by
    intro i
    rw [← hP]
    exact hF i
  have hFm : AEStronglyMeasurable F (volume.restrict Z) :=
    (aemeasurable_pi_iff.mpr fun i => (hF' i).aemeasurable).aestronglyMeasurable
  have hFLp := RoughGradient.memLp_vecEuclideanNorm hF'
  have hG : MemLp G P (volume.restrict Z) :=
    memLp_fluxMagnitude hlam (ham.mono_measure hle) hFm hFLp hfloor
  have hI := indicator_memVectorL2On (U := U) hd hZ hF
  have hJ : Integrable J (volume.restrict U) := (integrableOn_vecDot_of_memVectorL2On hI hg).neg
  have hAg : IntegrableOn (fun x => vecDot (matVecMul (a x) (u.grad x)) (u.grad x)) U :=
    integrableOn_vecDot_of_memVectorL2On (ha.memVectorL2On_matVecMul hg) hg
  have hFint := integrableOn_vecDot_of_memVectorL2On hI hg
  have heq := (hu.2.2.2.2.2.2.2 u).2.2
  simp only [zero_mul, integral_zero] at heq
  have he : (∫ x, W x ^ 2 ∂volume.restrict U) = ∫ x, J x ∂volume.restrict U := by
    calc
      _ = ∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (u.grad x) := by
        apply integral_congr_ae
        filter_upwards [ha.coercive] with x hx
        change formMagnitude (symmPart (a x)) (u.grad x) ^ 2 = _
        rw [formMagnitude, vecDot_matVecMul_symmPart,
          Real.sq_sqrt ((mul_nonneg hμ.le (vecNormSq_nonneg _)).trans (hx _)), vecDot_comm]
      _ = _ := by
        have hsum : (fun x => vecDot (matVecMul (a x) (u.grad x) + vecIndicator Z F x) (u.grad x)) =
            fun x => vecDot (matVecMul (a x) (u.grad x)) (u.grad x) +
              vecDot (vecIndicator Z F x) (u.grad x) := by
          funext x
          simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [hsum, integral_add hAg hFint] at heq
        rw [integral_neg]
        exact eq_neg_of_add_eq_zero_left heq
  have hJS : (∫ x, J x ∂volume.restrict U) = ∫ x in univ, J x ∂volume.restrict Z := by
    simp only [Measure.restrict_univ]
    rw [← Measure.restrict_restrict_of_subset hZU]
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact ae_of_all _ fun x hx => by
      simp only [J, vecIndicator, ite_eq_right hx, vecDot, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, neg_zero]
  have hdom : ∀ᵐ x ∂(volume.restrict Z).restrict univ, J x ≤ G x * W x := by
    rw [Measure.restrict_univ]
    filter_upwards [hfloor, ae_restrict_mem hZ] with x hx hxZ
    change -vecDot (vecIndicator Z F x) (u.grad x) ≤ _
    rw [vecIndicator, ite_eq_left hxZ]
    exact (neg_le_abs _).trans (abs_vecDot_le_formMagnitude (symmPart_posDef hlam hx) _ _)
  have hsub : (volume.restrict Z).restrict univ ≤ volume.restrict U := by
    simpa only [Measure.restrict_univ] using hle
  have henergy := energy_seminorm_le hd hsub hW hG (hJ.mono_measure hsub)
    (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ fun _ => Real.sqrt_nonneg _)
      hdom (he.trans hJS)
  have hcomp : eLpNorm G P (volume.restrict Z) ≤
      eLpNorm (fun x => (Real.sqrt lam)⁻¹ * vecEuclideanNorm (F x)) P (volume.restrict Z) := by
    apply eLpNorm_mono_ae_real hG.aestronglyMeasurable
    filter_upwards [hfloor] with x hx
    change ‖fluxMagnitude (a x) (F x)‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ fluxMagnitude (a x) (F x) from Real.sqrt_nonneg _)]
    exact fluxMagnitude_le hlam hx (F x)
  have hcomp' := ENNReal.toReal_mono (hFLp.const_mul (Real.sqrt lam)⁻¹).eLpNorm_ne_top hcomp
  change (eLpNorm G P (volume.restrict Z)).toReal ≤
    (eLpNorm ((Real.sqrt lam)⁻¹ • (fun x => vecEuclideanNorm (F x))) P
      (volume.restrict Z)).toReal at hcomp'
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal
    (inv_nonneg.mpr (Real.sqrt_nonneg _)), ENNReal.toReal_ofReal
    (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← hP] at hcomp'
  change _ ≤ (eLpNorm G P (volume.restrict Z)).toReal * _ at henergy
  rw [← hP, Measure.restrict_apply_univ] at henergy
  exact henergy.trans (mul_le_mul_of_nonneg_right hcomp' (Real.rpow_nonneg ENNReal.toReal_nonneg _))

end IsotropicDrift.Foundations.PatchCore
