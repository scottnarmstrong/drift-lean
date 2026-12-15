/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Summing the sweep estimates on disjoint pieces

The sum of the (p)-th powers over disjoint sets is used both
within one generation (Section 8) and across sweep components
(Section 8 and Section 13).
-/

public section

open MeasureTheory Set
open scoped ENNReal Function

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d : ℕ}

/-- Monotonicity of the unnormalized Euclidean vector seminorm under
restriction of the domain. -/
theorem vecLpNorm_mono_domain {p : ℝ≥0∞} {U V : Set (Vec d)} (h : U ⊆ V)
    (F : Vec d → Vec d) :
    vecLpNorm p U F ≤ vecLpNorm p V F :=
  eLpNorm_mono_measure _ (Measure.restrict_mono_set _ h)

/-- The triangle inequality for the unnormalized Euclidean vector
seminorm on an arbitrary measurable domain. -/
theorem vecLpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {U : Set (Vec d)}
    {F G : Vec d → Vec d}
    (hF : AEMeasurable F (volume.restrict U)) (hG : AEMeasurable G (volume.restrict U)) :
    vecLpNorm p U (fun x => F x + G x) ≤ vecLpNorm p U F + vecLpNorm p U G := by
  unfold vecLpNorm
  refine (eLpNorm_mono_ae_real
    (g := (fun x => vecEuclideanNorm (F x)) + fun x => vecEuclideanNorm (G x))
    ((measurable_vecEuclideanNorm.comp_aemeasurable (hF.add hG)).aestronglyMeasurable) ?_).trans
    (eLpNorm_add_le hp)
  exact Filter.Eventually.of_forall fun x => by
    change ‖vecEuclideanNorm (F x + G x)‖ ≤ _
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact vecEuclideanNorm_add_le _ _

private theorem vecLpNorm_rpow_eq {p : ℝ≥0∞} (hp : 0 < p) (hpt : p ≠ ∞)
    {U : Set (Vec d)} {F : Vec d → Vec d}
    (hF : AEMeasurable F (volume.restrict U)) :
    vecLpNorm p U F ^ p.toReal =
      ∫⁻ x in U, ‖vecEuclideanNorm (F x)‖ₑ ^ p.toReal := by
  have hpR := ENNReal.toReal_pos hp.ne' hpt
  have hm : AEStronglyMeasurable (fun x => vecEuclideanNorm (F x)) (volume.restrict U) :=
    (measurable_vecEuclideanNorm.comp_aemeasurable hF).aestronglyMeasurable
  unfold vecLpNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp.ne' hpt hm,
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hpR.ne', ENNReal.rpow_one]

/-- A common constant in the local (L^p) estimates is preserved
when the estimates are summed over disjoint domains. -/
theorem vecLpNorm_iUnion_le {ι : Type*} [Countable ι] {p : ℝ≥0∞}
    (hp : 0 < p) (hpt : p ≠ ∞) {U V : ι → Set (Vec d)}
    (hU : ∀ i, MeasurableSet (U i)) (hV : ∀ i, MeasurableSet (V i))
    (hUd : Pairwise (Disjoint on U)) (hVd : Pairwise (Disjoint on V))
    {F G : Vec d → Vec d} (hF : AEMeasurable F (volume.restrict (⋃ i, V i)))
    (hG : AEMeasurable G (volume.restrict (⋃ i, U i))) {K : ℝ≥0∞}
    (hK : ∀ i, vecLpNorm p (U i) G ≤ K * vecLpNorm p (V i) F) :
    vecLpNorm p (⋃ i, U i) G ≤ K * vecLpNorm p (⋃ i, V i) F := by
  have hpR := ENNReal.toReal_pos hp.ne' hpt
  apply (ENNReal.rpow_le_rpow_iff hpR).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpR.le, vecLpNorm_rpow_eq hp hpt hF,
    vecLpNorm_rpow_eq hp hpt hG, lintegral_iUnion hU hUd, lintegral_iUnion hV hVd,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  have hFi := hF.mono_measure (Measure.restrict_mono_set volume (subset_iUnion V i))
  have hGi := hG.mono_measure (Measure.restrict_mono_set volume (subset_iUnion U i))
  rw [← vecLpNorm_rpow_eq hp hpt hFi, ← vecLpNorm_rpow_eq hp hpt hGi,
    ← ENNReal.mul_rpow_of_nonneg _ _ hpR.le]
  exact ENNReal.rpow_le_rpow (hK i) hpR.le

end IsotropicDrift.Foundations.SweepCore
