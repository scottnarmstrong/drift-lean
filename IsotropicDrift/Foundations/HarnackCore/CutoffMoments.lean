/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.Weight
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import PDEFoundation.Measure.LpPower
import PDEFoundation.Sobolev.Ch4.LipschitzProduct
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Cutoff errors and moments

The estimate for (P) and the moment conversion in
Section 9.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.HarnackCore

variable {d : ℕ} {U E V : Set (Vec d)} {lam : ℝ}

/-- A nonnegative continuous ramp has gradient zero at every point where it
vanishes, including the outer boundary of the ramp. -/
theorem classicalGradient_eq_zero_of_eq_zero {ξ : Vec d → ℝ} (hn : ∀ y, 0 ≤ ξ y)
    {x : Vec d} (hx : ξ x = 0) : classicalGradient ξ x = 0 := by
  have hm : IsLocalMin ξ x := by
    apply Eventually.of_forall
    intro y
    rw [hx]
    exact hn y
  funext i
  simp only [classicalGradient, hm.fderiv_eq_zero, zero_apply, Pi.zero_apply]

/-- The cutoff error (P) is bounded by the weighted (L²) mass of the power
on the outer sublevel, as in Section 9. -/
theorem cutoff_error_le {Z ξ : Vec d → ℝ} {L : ℝ}
    (hZU : MemLp Z 2 (volume.restrict U)) (hE : MeasurableSet E) (hV : MeasurableSet V)
    (hVU : V ⊆ U) (hξ : EucLip L ξ) (hL : 0 ≤ L)
    (hξ₀ : ∀ x, 0 ≤ ξ x) (hξV : EqOn ξ (fun _ => 0) Vᶜ)
    (hgrad : ∀ᵐ x ∂volume.restrict U, x ∉ E → classicalGradient ξ x = 0)
    (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hd : 3 ≤ d) :
    (eLpNorm (fun x => |Z x| * vecEuclideanNorm (classicalGradient ξ x)) 2 (volume.restrict U)).toReal ≤
      L * (eLpNorm Z 2 ((weightedMeasure U E lam).restrict V)).toReal := by
  let P := fun x => |Z x| * vecEuclideanNorm (classicalGradient ξ x)
  let S := V ∩ E
  let μ := volume.restrict U
  let ν := (weightedMeasure U E lam).restrict V
  have hS : MeasurableSet S := hV.inter hE
  have hSm : volume.restrict S ≤ ν := by
    dsimp only [S, ν]
    rw [weightedMeasure_eq U hE, Measure.restrict_add, Measure.restrict_restrict hV,
      ← inter_assoc, inter_eq_left.mpr hVU]
    exact Measure.le_add_right le_rfl
  have hνU : ν ≤ μ := Measure.restrict_le_self.trans (weightedMeasure_le_and_ge U hE hlam hlam₁ hd).2
  have hZν := hZU.mono_measure hνU
  have hw : AEStronglyMeasurable (classicalGradient ξ) μ :=
    (aemeasurable_pi_iff.mpr fun i =>
      ((EucLip.aestronglyMeasurable_partialDeriv i).mono_measure Measure.restrict_le_self).aemeasurable).aestronglyMeasurable
  have hPm : AEStronglyMeasurable P μ :=
    hZU.abs.aestronglyMeasurable.mul (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hw)
  have hle : eLpNorm P 2 μ ≤ ENNReal.ofReal L * eLpNorm Z 2 ν := by
    calc
      _ ≤ eLpNorm (L • S.indicator Z) 2 μ := by
        apply eLpNorm_mono_ae hPm
        filter_upwards [hgrad, ae_restrict_of_ae (hξ.ae_differentiableAt hL)] with x he hx
        have hn := vecEuclideanNorm_nonneg (classicalGradient ξ x)
        by_cases hs : x ∈ S
        · rw [show P x = |Z x| * vecEuclideanNorm (classicalGradient ξ x) by rfl,
            Pi.smul_apply, smul_eq_mul, indicator_of_mem hs]
          simp only [norm_mul, Real.norm_of_nonneg hL, Real.norm_eq_abs, abs_abs, abs_of_nonneg hn]
          rw [mul_comm L]
          exact mul_le_mul_of_nonneg_left (hξ.vecEuclideanNorm_classicalGradient_le hL hx) (abs_nonneg _)
        · have hz : classicalGradient ξ x = 0 := by
            by_cases hv : x ∈ V
            · exact he (fun he' => hs ⟨hv, he'⟩)
            · exact classicalGradient_eq_zero_of_eq_zero hξ₀ (hξV hv)
          simp only [P, hz, vecEuclideanNorm_eq_zero_iff.mpr rfl, mul_zero, norm_zero, norm_nonneg]
      _ = ENNReal.ofReal L * eLpNorm Z 2 (volume.restrict S) := by
        rw [eLpNorm_const_smul, eLpNorm_indicator_eq_eLpNorm_restrict hS,
          Measure.restrict_restrict hS, inter_eq_left.mpr (inter_subset_left.trans hVU),
          Real.enorm_eq_ofReal hL]
      _ ≤ _ := by gcongr
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZν.eLpNorm_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] at hh

/-- Squared (L²) norms are the outer moments in Section 9. -/
theorem ofReal_sq_toReal_eLpNorm_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal ((eLpNorm f 2 μ).toReal ^ 2) = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  rw [PDE.toReal_eLpNorm_two_sq_eq_integral_sq hf]
  exact ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)

/-- The inner moment in Section 9 is the squared (L^{2κ}) norm. -/
theorem lintegral_sq_rpow_eq_eLpNorm_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {κ : ℝ} (hκ : 0 < κ) :
    (∫⁻ x, ENNReal.ofReal (f x ^ 2) ^ κ ∂μ) ^ (1 / κ) =
      eLpNorm f (ENNReal.ofReal (2 * κ)) μ ^ (2 : ℝ) := by
  have hq : 0 < 2 * κ := mul_pos (by norm_num) hκ
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul,
    show 1 / (2 * κ) * 2 = 1 / κ by field_simp]
  congr 1
  apply lintegral_congr
  intro x
  have he : (ENNReal.ofReal |f x|) ^ (2 : ℝ) = ENNReal.ofReal (f x ^ 2) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two, sq_abs]
  rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_mul, he]

end IsotropicDrift.Foundations.HarnackCore

end
