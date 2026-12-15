/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Choice of scale and rearrangement for the contraction claim

The paper, Section 10.
-/

public section

namespace IsotropicDrift.Foundations.ContractionClaim

/-- The dimensional scale requirements in Section 10 are compatible.
Choose the power of three after fixing the dimensional constant. -/
theorem exists_scale (d : ℕ) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    ∃ k : ℕ, 2080 * Real.sqrt d ≤ (3 : ℝ) ^ k ∧ 4 ≤ (3 : ℝ) ^ k ∧ C₁ * ((3 : ℝ) ^ k)⁻¹ ^ 2 ≤ 1 / 4 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    (max (2080 * Real.sqrt d) (4 * C₁)) (show (1 : ℝ) < 3 by norm_num)
  have hscale := (le_max_left _ _).trans hk.le
  have hCscale := (le_max_right _ _).trans hk.le
  have hka : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have hkpos := zero_lt_one.trans_le hka
  have hsq : (3 : ℝ) ^ k ≤ (3 ^ k : ℝ) ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right hkpos.le hka
  refine ⟨k, hscale, ?_, ?_⟩
  · linarith only [hCscale, hC₁]
  rw [inv_pow ((3 : ℝ) ^ k) 2, ← div_eq_mul_inv]
  apply (div_le_iff₀ (sq_pos_of_pos hkpos)).2
  have h := hCscale.trans hsq
  linarith only [h]

/-- The final rearrangement in Section 10.
Here the squared reciprocal of the chosen scale contributes at most one quarter. -/
theorem deficit_le_of_fluctuation_bound {C₁ ξ K D dℓ T : ℝ}
    (hC₁ : 1 ≤ C₁) (hD : 0 ≤ D) (hξ : C₁ * ξ ≤ 1 / 4)
    (hK : C₁ * K⁻¹ ^ 2 ≤ 1 / 4)
    (h : D ≤ C₁ * (D - dℓ) + C₁ * (ξ + K⁻¹ ^ 2) * D + 2 * (T - D) ^ 2) :
    dℓ ≤ (1 - 2 * (1 / (4 * C₁))) * D + 2 * (T - D) ^ 2 := by
  have hCpos : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hsum : C₁ * (ξ + K⁻¹ ^ 2) ≤ 1 / 2 := by
    rw [mul_add]
    linarith only [hξ, hK]
  have hD' := mul_le_mul_of_nonneg_right hsum hD
  have hhalf : 2 * (1 / (4 * C₁)) = (1 / 2) / C₁ := by
    rw [div_mul_eq_div_div, ← mul_div_assoc]
    norm_num
  have herror : 2 * (T - D) ^ 2 ≤ C₁ * (2 * (T - D) ^ 2) :=
    le_mul_of_one_le_left (by positivity) hC₁
  suffices C₁ * dℓ ≤ C₁ * ((1 - 2 * (1 / (4 * C₁))) * D + 2 * (T - D) ^ 2) from
    le_of_mul_le_mul_left this hCpos
  have hcancel : C₁ * ((1 / 2) / C₁) = 1 / 2 := by
    rw [mul_div_left_comm, div_self hCpos.ne', mul_one]
  rw [hhalf, mul_add, ← mul_assoc, mul_sub, mul_one, hcancel, sub_mul]
  rw [mul_sub _ D dℓ] at h
  linarith only [h, hD', herror]

end IsotropicDrift.Foundations.ContractionClaim

end
