/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Inequalities.ConvexRieszOperator
public import PDEFoundation.Sobolev.Inequalities.SmoothSegment
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The local scalar segment potential

Section 7 of an earlier version. The averaging set lies among
the centres of a star-shaped patch. The local potential recovers
the difference from the average on smooth gradients.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The local scalar primitive defined using only the field on the patch. -/
@[expose] noncomputable def segmentPotential {d : ℕ} (U A : Set (Vec d))
    (Y : Vec d → Vec d) (x : Vec d) : ℝ :=
  (volume A).toReal⁻¹ * ∫ y in A, ∫ s in Ioc (0 : ℝ) 1,
    vecDot (U.indicator Y (x + s • (y - x))) (y - x)

/-- The absolute integrand of the local scalar primitive is bounded
by the order-one Riesz potential after averaging the segments. -/
theorem lintegral_segmentPotential_integrand_le_riesz {d : ℕ} (hd : 0 < d)
    {U A : Set (Vec d)} (hU : MeasurableSet U) (hA : MeasurableSet A)
    {D : ℝ} (hD : 0 < D) {x : Vec d}
    (hAx : ∀ y ∈ A, vecEuclideanNorm (x - y) ≤ D)
    {Y : Vec d → Vec d} (hY : Measurable Y) :
    (∫⁻ y in A, ∫⁻ s in Ioc (0 : ℝ) 1,
      ‖vecDot (U.indicator Y (x + s • (y - x))) (y - x)‖ₑ) ≤
      ENNReal.ofReal (D ^ d / d) *
        lintegralRieszOn U (fun z => ENNReal.ofReal (vecEuclideanNorm (Y z))) x := by
  let g := fun z => ENNReal.ofReal (vecEuclideanNorm (U.indicator Y z))
  have hg : Measurable g := (measurable_vecEuclideanNorm.comp (hY.indicator hU)).ennreal_ofReal
  have hnorm (y : Vec d) (s : ℝ) :
      ‖vecDot (U.indicator Y (x + s • (y - x))) (y - x)‖ₑ ≤
        g (x + s • (y - x)) * ENNReal.ofReal (vecEuclideanNorm (x - y)) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (vecEuclideanNorm_nonneg _),
      ← show vecEuclideanNorm (y - x) = vecEuclideanNorm (x - y) by
        rw [← neg_sub x y, vecEuclideanNorm_neg]]
    exact ENNReal.ofReal_le_ofReal (abs_vecDot_le_vecEuclideanNorm_mul _ _)
  have hriesz : (∫⁻ z, ENNReal.ofReal (vecEuclideanNorm (x - z) ^ ((1 : ℝ) - d)) * g z) =
      lintegralRieszOn U (fun z => ENNReal.ofReal (vecEuclideanNorm (Y z))) x := by
    unfold lintegralRieszOn
    rw [← lintegral_indicator hU]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ U
    · simp only [g, indicator_of_mem hz]
    · simp only [g, indicator_of_notMem hz, vecEuclideanNorm_eq_zero_iff.mpr rfl,
        ENNReal.ofReal_zero, mul_zero]
  refine (lintegral_mono fun y => lintegral_mono (hnorm y)).trans ?_
  rw [← hriesz]
  exact lintegral_lintegral_segment_le_riesz hd hg x hD hA hAx

/-- The local scalar primitive has the order-one pointwise Riesz majorant. -/
theorem enorm_segmentPotential_le_riesz {d : ℕ} (hd : 0 < d)
    {U A : Set (Vec d)} (hU : MeasurableSet U) (hA : MeasurableSet A)
    {D : ℝ} (hD : 0 < D) {x : Vec d}
    (hAx : ∀ y ∈ A, vecEuclideanNorm (x - y) ≤ D)
    {Y : Vec d → Vec d} (hY : Measurable Y) :
    ‖segmentPotential U A Y x‖ₑ ≤
      ENNReal.ofReal ((volume A).toReal⁻¹ * (D ^ d / d)) *
        lintegralRieszOn U (fun z => ENNReal.ofReal (vecEuclideanNorm (Y z))) x := by
  rw [segmentPotential, enorm_mul, Real.enorm_eq_ofReal_abs,
    abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg), ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    mul_assoc]
  apply mul_le_mul_right
  refine ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y =>
    enorm_integral_le_lintegral_enorm _)).trans ?_
  exact lintegral_segmentPotential_integrand_le_riesz hd hU hA hD hAx hY

/-- Applying the local primitive to a smooth gradient gives the centre
average minus the original scalar value. -/
theorem segmentPotential_classicalGradient {d : ℕ} {U A : Set (Vec d)}
    {x : Vec d} (hAm : MeasurableSet A) (hA : volume A ≠ ⊤) (hA₀ : volume A ≠ 0)
    (hseg : ∀ y ∈ A, segment ℝ y x ⊆ U) {u : Vec d → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hui : IntegrableOn u A) :
    segmentPotential U A (classicalGradient u) x = integralAverage A u - u x := by
  have hSeg (y : Vec d) (hy : y ∈ A) :
      (∫ s in Ioc (0 : ℝ) 1,
        vecDot (U.indicator (classicalGradient u) (x + s • (y - x))) (y - x)) =
      u y - u x := by
    rw [sub_eq_integral_vecDot_classicalGradient_along_segment hu y x,
      intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    rw [segmentBlend_eq_add_smul_sub]
    have hb : x + s • (y - x) ∈ segment ℝ y x := by
      rw [segment_symm, segment_eq_image_lineMap]
      exact ⟨s, ⟨hs.1.le, hs.2⟩, by
        rw [AffineMap.lineMap_apply_module]
        module⟩
    rw [indicator_of_mem (hseg y hy hb)]
  unfold segmentPotential
  rw [setIntegral_congr_fun hAm hSeg, integral_sub hui (integrableOn_const hA),
    setIntegral_const, smul_eq_mul, integralAverage, mul_sub]
  have hp : (volume A).toReal ≠ 0 := (ENNReal.toReal_pos hA₀ hA).ne'
  field_simp
  rfl

end IsotropicDrift.Foundations.Bogovskii
