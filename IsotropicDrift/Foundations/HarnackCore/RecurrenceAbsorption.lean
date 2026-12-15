/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IsotropicDrift.Foundations.HarnackTools.Absorption

/-!
# Young absorption for the power recurrence

The absorption of the exterior and interior drift contributions in
Section 9.
-/

public section

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

/-- The scalar absorption of Section 9, with the two drift
powers `3` and `2` shown separately. -/
theorem absorb_power_recurrence {CE CI : ℝ} (hCE : 0 ≤ CE) (hCI : 0 ≤ CI) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {X Y P J m ηE ηI δ : ℝ}, 0 ≤ X → 0 ≤ Y → 0 ≤ P → 0 ≤ m → 0 < δ →
        P ≤ Y / δ →
        J ^ 2 ≤ CE * ηE ^ 2 * X ^ (2 / 3 : ℝ) * Y ^ (2 / 3 : ℝ) +
          CI * ηI ^ 2 * X ^ (1 / 2 : ℝ) * Y →
        X ≤ 260 * ((1 + m) * P ^ 2 + m * J ^ 2) →
        X ≤ C * ((1 + m) / δ ^ 2 + (m * ηE ^ 2) ^ 3 + (m * ηI ^ 2) ^ 2) * Y ^ 2 := by
  let C := max 780 (max (27 * (260 * CE) ^ 3) (9 * (260 * CI) ^ 2))
  have hC₁ : (780 : ℝ) ≤ C := le_max_left _ _
  have hC₂ : 27 * (260 * CE) ^ 3 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃ : 9 * (260 * CI) ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, (by norm_num : (1 : ℝ) ≤ 780).trans hC₁, ?_⟩
  intro X Y P J m ηE ηI δ hX hY hP hm hδ hp hj henergy
  let A := (1 + m) / δ ^ 2
  let B := m * ηE ^ 2
  let D := m * ηI ^ 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := mul_nonneg hm (sq_nonneg _)
  have hD : 0 ≤ D := mul_nonneg hm (sq_nonneg _)
  let a := 260 * A * Y ^ 2
  let b := (260 * CE) * B * Y ^ (2 / 3 : ℝ)
  let c := (260 * CI) * D * Y
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hfirst : X ≤ a + b * X ^ (2 / 3 : ℝ) + c * X ^ (1 / 2 : ℝ) := by
    have hp' := pow_le_pow_left₀ hP hp 2
    refine (henergy.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hp' (by positivity)) (mul_le_mul_of_nonneg_left hj hm))
      (by norm_num))).trans_eq ?_
    rw [div_pow]
    dsimp only [A, B, D, a, b, c]
    ring
  have hcube : (Y ^ (2 / 3 : ℝ)) ^ 3 = Y ^ 2 := by
    rw [← Real.rpow_mul_natCast hY, show (2 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = 2 by norm_num, Real.rpow_two]
  calc
    X ≤ 3 * a + 27 * b ^ 3 + 9 * c ^ 2 := le_of_young_two_thirds_half hX ha hb hc hfirst
    _ = (780 * A + (27 * (260 * CE) ^ 3) * B ^ 3 + (9 * (260 * CI) ^ 2) * D ^ 2) * Y ^ 2 := by
      dsimp only [a, b, c]
      simp only [mul_pow, hcube]
      ring
    _ ≤ (C * A + C * B ^ 3 + C * D ^ 2) * Y ^ 2 := by
      gcongr
    _ = C * (A + B ^ 3 + D ^ 2) * Y ^ 2 := by ring

end IsotropicDrift.Foundations.HarnackCore

end
