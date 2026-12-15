/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The deterministic enlargement of both minimal scales in Section 5
preserves the two tails of Section 1. -/

public section

open MeasureTheory

namespace IsotropicDrift.MainDeduction

/-- Both scales may be enlarged by the same deterministic threshold. The new
tail constant is chosen before the probability space and the random scales
(Section 5 and Section 1). -/
theorem enlarge_minimal_scales (d : ℕ) (R₀ c C₀ : ℝ) (hc : 0 < c) :
    ∃ C₁ : ℝ, ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Xbd X : Ω → ℝ), Measurable Xbd → Measurable X →
      (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) →
      (∀ R : ℝ, 1 ≤ R →
        P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
        P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) →
      let Ybd := fun ω => max R₀ (Xbd ω)
      let Y := fun ω => max R₀ (X ω)
      Measurable Ybd ∧ Measurable Y ∧ (∀ ω, 1 ≤ Ybd ω ∧ Ybd ω ≤ Y ω) ∧
      ∀ R : ℝ, 1 ≤ R →
        P {ω | R < Ybd ω} ≤ ENNReal.ofReal (C₁ * Real.exp (-c * Real.log R ^ 2)) ∧
        P {ω | R < Y ω} ≤ ENNReal.ofReal (C₁ * R ^ (-((10 : ℝ) ^ 4 * d))) := by
  let T := max 1 R₀
  let q : ℝ := (10 : ℝ) ^ 4 * d
  let C₁ := max C₀ (max (Real.exp (c * Real.log T ^ 2)) (T ^ q))
  refine ⟨C₁, ?_⟩
  intro Ω _ P _ Xbd X hmb hm hord htail Ybd Y
  have hmax : Measurable fun x : ℝ => max R₀ x := (continuous_const.max continuous_id).measurable
  refine ⟨hmax.comp hmb, hmax.comp hm, fun ω =>
    ⟨(hord ω).1.trans (le_max_right _ _), max_le_max_left _ (hord ω).2⟩, ?_⟩
  intro R hR
  have hb : 0 < R := zero_lt_one.trans_le hR
  by_cases hlarge : R₀ ≤ R
  · obtain ⟨h₁, h₂⟩ := htail R hR
    have he (Z : Ω → ℝ) : {ω | R < max R₀ (Z ω)} = {ω | R < Z ω} := by
      ext ω
      exact lt_max_iff.trans (or_iff_right (not_lt_of_ge hlarge))
    change P {ω | R < max R₀ (Xbd ω)} ≤ _ ∧ P {ω | R < max R₀ (X ω)} ≤ _
    rw [he, he]
    exact ⟨h₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_nonneg _))), h₂.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hb.le _)))⟩
  · have hRT : R ≤ T := (lt_of_not_ge hlarge).le.trans (le_max_right _ _)
    have hlog := Real.log_le_log hb hRT
    have hsq := pow_le_pow_left₀ (Real.log_nonneg hR) hlog 2
    have he : Real.exp (c * Real.log R ^ 2) ≤ C₁ :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hc.le)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hq : 0 ≤ q := by positivity
    have hpow : R ^ q ≤ C₁ := (Real.rpow_le_rpow hb.le hRT hq).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    constructor
    · apply (prob_le_one : P {ω | R < Ybd ω} ≤ 1).trans
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      calc
        1 = Real.exp (c * Real.log R ^ 2) * Real.exp (-c * Real.log R ^ 2) := by
          rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    · apply (prob_le_one : P {ω | R < Y ω} ≤ 1).trans
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      calc
        1 = R ^ q * R ^ (-q) := by rw [← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hb.le _)

end IsotropicDrift.MainDeduction

end
