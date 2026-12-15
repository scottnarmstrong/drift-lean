/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import IsotropicDrift.Foundations.HarnackTools.Constants

/-!
# Harnack measure

Section 9 of an earlier version.
-/

@[expose] public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

private theorem harnackKappa_bounds {d : ℕ} (hd : 3 ≤ d) :
    1 < harnackKappa d ∧ harnackKappa d ≤ 2 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨harnackKappa_gt_one (by linarith only [hd']), harnackKappa_le_two hd'⟩

/-- The measure with density `1_E + λ^κ 1_{Eᶜ}` on the equation patch `U`
(Section 9 of an earlier version). -/
noncomputable def weightedMeasure {d : ℕ} (U E : Set (Vec d)) (lam : ℝ) :
    Measure (Vec d) :=
  (volume.restrict U).withDensity
    (E.indicator (fun _ => 1) + Eᶜ.indicator (fun _ => ENNReal.ofReal (lam ^ harnackKappa d)))

/-- The decomposition of the Harnack measure into its exterior and interior parts
(Section 9 of an earlier version). -/
theorem weightedMeasure_eq {d : ℕ} (U : Set (Vec d)) {E : Set (Vec d)}
    (hE : MeasurableSet E) (lam : ℝ) :
    weightedMeasure U E lam =
      volume.restrict (U ∩ E) + ENNReal.ofReal (lam ^ harnackKappa d) • volume.restrict (U ∩ Eᶜ) := by
  classical
  rw [weightedMeasure, withDensity_add_left (measurable_const.indicator hE) _,
    withDensity_indicator hE, withDensity_indicator hE.compl,
    withDensity_const, withDensity_const, one_smul,
    Measure.restrict_restrict hE, Measure.restrict_restrict hE.compl]
  rw [inter_comm E U, inter_comm Eᶜ U]

/-- Positive floor gives the same null sets as Lebesgue measure on the equation patch
(Section 9 of an earlier version). -/
theorem ae_weightedMeasure_eq {d : ℕ} (U : Set (Vec d)) {E : Set (Vec d)}
    (hE : MeasurableSet E) {lam : ℝ} (hlam : 0 < lam) :
    ae (weightedMeasure U E lam) = ae (volume.restrict U) := by
  classical
  refine le_antisymm (withDensity_absolutelyContinuous _ _).ae_le ?_
  apply (withDensity_absolutelyContinuous' ?_ ?_).ae_le
  · exact ((measurable_const.indicator hE).add
      (measurable_const.indicator hE.compl)).aemeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ E <;>
      simp [Set.indicator, hx, Real.rpow_pos_of_pos hlam]

/-- The weight never increases Lebesgue measure and is bounded below by
λ^κ times Lebesgue measure on its full patch. -/
theorem weightedMeasure_le_and_ge {d : ℕ} (U : Set (Vec d)) {E : Set (Vec d)}
    (hE : MeasurableSet E) {lam : ℝ} (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hd : 3 ≤ d) :
    ENNReal.ofReal (lam ^ harnackKappa d) • volume.restrict U ≤ weightedMeasure U E lam ∧
      weightedMeasure U E lam ≤ volume.restrict U := by
  let c := ENNReal.ofReal (lam ^ harnackKappa d)
  have hc : c ≤ 1 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hlam.le hlam₁
      ((harnackKappa_bounds hd).1.trans' zero_lt_one).le)
  have hsplit : volume.restrict (U ∩ E) + volume.restrict (U ∩ Eᶜ) = volume.restrict U := by
    rw [inter_comm U E, inter_comm U Eᶜ, ← Measure.restrict_restrict hE,
      ← Measure.restrict_restrict hE.compl,
      Measure.restrict_add_restrict_compl hE]
  rw [weightedMeasure_eq U hE]
  change c • volume.restrict U ≤ _ ∧ _ ≤ volume.restrict U
  have hsmul (ν : Measure (Vec d)) : c • ν ≤ ν := by
    apply Measure.le_iff.mpr
    intro s _
    rw [Measure.smul_apply]
    exact mul_le_of_le_one_left' hc
  constructor
  · rw [← hsplit, smul_add]
    exact add_le_add_left (hsmul _) _
  · exact (add_le_add_right (hsmul _) _).trans_eq hsplit

/-- On a fixed measurable exterior the two restricted measures agree. -/
theorem weightedMeasure_restrict_exterior {d : ℕ} (U : Set (Vec d))
    {E : Set (Vec d)} (hE : MeasurableSet E) (lam : ℝ) :
    (weightedMeasure U E lam).restrict E = volume.restrict (U ∩ E) := by
  rw [weightedMeasure_eq U hE, Measure.restrict_add, Measure.restrict_smul,
    Measure.restrict_restrict hE, Measure.restrict_restrict hE]
  simp [inter_left_comm]

/-- The scaled interior weight pays exactly one power of λ in the
squared norm at exponent 2κ. -/
theorem norm_two_kappa_weighted_interior {d : ℕ} {ν : Measure (Vec d)}
    (f : Vec d → ℝ) {lam : ℝ} (hlam : 0 < lam) (hd : 3 ≤ d) :
    eLpNorm f (ENNReal.ofReal (2 * harnackKappa d)) (ENNReal.ofReal (lam ^ harnackKappa d) • ν) =
      ENNReal.ofReal (Real.sqrt lam) * eLpNorm f (ENNReal.ofReal (2 * harnackKappa d)) ν := by
  have hk : 0 < harnackKappa d := zero_lt_one.trans (harnackKappa_bounds hd).1
  have hp : 0 < 2 * harnackKappa d := mul_pos (by norm_num) hk
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hp.le]
  change ENNReal.ofReal (lam ^ harnackKappa d) ^ (2 * harnackKappa d)⁻¹ * _ = _
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hlam _),
    ← Real.rpow_mul hlam.le]
  congr 2
  rw [Real.sqrt_eq_rpow]
  congr 1
  field_simp

/-- The ordinary L² norm is controlled with the factor λ^(-κ/2),
including fields supported only on one observation sublevel. -/
theorem eLpNorm_two_volume_le_weighted {d : ℕ} (U : Set (Vec d))
    {E : Set (Vec d)} (hE : MeasurableSet E) {lam : ℝ}
    (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hd : 3 ≤ d) (f : Vec d → ℝ) :
    eLpNorm f 2 (volume.restrict U) ≤
      ENNReal.ofReal (lam ^ (-(harnackKappa d / 2))) * eLpNorm f 2 (weightedMeasure U E lam) := by
  let c := ENNReal.ofReal (lam ^ harnackKappa d)
  have hle := eLpNorm_mono_measure (p := (2 : ℝ≥0∞)) f
    (weightedMeasure_le_and_ge U hE hlam hlam₁ hd).1
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)] at hle
  have hr : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by simp
  rw [hr] at hle
  change c ^ (1 / 2 : ℝ) * eLpNorm f 2 (volume.restrict U) ≤ _ at hle
  have hc : c ^ (1 / 2 : ℝ) = ENNReal.ofReal (lam ^ (harnackKappa d / 2)) := by
    rw [show c = ENNReal.ofReal (lam ^ harnackKappa d) by rfl,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hlam _), ← Real.rpow_mul hlam.le]
    congr 2
    ring
  have hd₀ : 0 < lam ^ (harnackKappa d / 2) := Real.rpow_pos_of_pos hlam _
  have hcinv : (c ^ (1 / 2 : ℝ))⁻¹ = ENNReal.ofReal (lam ^ (-(harnackKappa d / 2))) := by
    rw [hc, ← ENNReal.ofReal_inv_of_pos hd₀, ← Real.rpow_neg hlam.le]
  rw [← hcinv, mul_comm ((c ^ (1 / 2 : ℝ))⁻¹), ← div_eq_mul_inv]
  refine (ENNReal.le_div_iff_mul_le (Or.inl ?_) (Or.inl ?_)).2 ?_
  · rw [hc]
    exact (ENNReal.ofReal_pos.mpr hd₀).ne'
  · rw [hc]
    exact ENNReal.ofReal_ne_top
  · exact (mul_comm _ _).trans_le hle

end IsotropicDrift.Foundations.HarnackCore

end
