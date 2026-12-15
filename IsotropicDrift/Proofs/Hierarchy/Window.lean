/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Radius windows for consecutive generations
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem exp_next_window (τ : ℝ) (hτ : 0 < τ) (hτmax : τ ≤ 1 / 128)
    (m₀ i : ℕ) :
    (1 - 2.1 * τ) * Scales.exponent τ m₀ (i + 8) -
      2.25 * τ * Scales.exponent τ m₀ (i + 7) - Scales.exponent τ m₀ i ≤
      8 - 0.35 * τ * Scales.exponent τ m₀ (i + 7) := by
  let q : ℝ := 1 + τ / 2
  have hq : 1 ≤ q := by dsimp [q]; linarith only [hτ]
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hInv : 1 - τ / 2 ≤ q⁻¹ := by
    rw [← one_div, le_div_iff₀ hqp]
    dsimp [q]
    nlinarith only [sq_nonneg τ]
  have hBern := one_add_mul_sub_le_pow (a := q⁻¹)
    (show -1 ≤ q⁻¹ from (by norm_num : (-1 : ℝ) ≤ 0).trans (inv_nonneg.mpr hqp.le)) 7
  norm_num at hBern
  have hc : 1 - 3.5 * τ ≤ (q ^ 7)⁻¹ := by
    linarith only [hBern, hInv]
  have h₁ := (Scales.exponent_iterate (m₀ := m₀) hτ.le i 7 (by decide)).2
  change (Scales.exponent τ m₀ (i + 7) : ℝ) <
    q ^ 7 * Scales.exponent τ m₀ i + 7 * q ^ 6 at h₁
  have h₂ : (Scales.exponent τ m₀ (i + 7) : ℝ) / q ^ 7 <
      Scales.exponent τ m₀ i + 7 := by
    apply (div_lt_iff₀ (pow_pos hqp _)).2
    calc
      _ < q ^ 7 * Scales.exponent τ m₀ i + 7 * q ^ 6 := h₁
      _ ≤ _ := by
        rw [add_mul, mul_comm (Scales.exponent τ m₀ i : ℝ)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hq (by decide : 6 ≤ 7)) (show (0 : ℝ) ≤ 7 by norm_num)) _
  have h₃ := mul_le_mul_of_nonneg_right hc
    (Nat.cast_nonneg (Scales.exponent τ m₀ (i + 7)) : (0 : ℝ) ≤ _)
  rw [← div_eq_inv_mul] at h₃
  have hn := (Scales.exponent_step_bounds (m₀ := m₀) hτ.le (i + 7)).2
  have hf : 0 ≤ 1 - 2.1 * τ := by linarith only [hτmax]
  have hn' := mul_le_mul_of_nonneg_left hn.le hf
  have hcoef : (1 - 2.1 * τ) * (1 + τ / 2) ≤ 1 - 1.6 * τ := by
    nlinarith only [sq_nonneg τ]
  have hcoef' := mul_le_mul_of_nonneg_right hcoef
    (Nat.cast_nonneg (Scales.exponent τ m₀ (i + 7)) : (0 : ℝ) ≤ _)
  rw [mul_add, ← mul_assoc] at hn'
  linarith only [hτ, h₂, h₃, hn', hcoef']

theorem hierarchy_tau_le : K.tau α ≤ 1 / 128 :=
  (min_le_right ..).trans ((min_le_right ..).trans (by linarith only [K.gammaA_le]))

/-- An upper radius window is smaller than the next lower window by a decaying power. -/
theorem hierarchy_next_window (S : ScaleParameters K α) (k : ℕ) (hk : 9 ≤ k) :
    S.r (k - 1) ^ (-(2.25 * K.tau α)) * S.r k ≤
      (3 : ℝ) ^ (8 : ℝ) * S.r (k - 9) ^ (-0.35 * K.tau α) *
        (S.r k ^ (2.1 * K.tau α) * S.r (k - 8)) := by
  have hτ : 0 < K.tau α := hierarchy_tau_pos S.one_lt_alpha
  have he := exp_next_window _ hτ hierarchy_tau_le S.mBase (k - 8 + 2)
  have h₇ : k - 8 + 2 + 7 = k - 1 + 2 := by omega
  have h₈ : k - 8 + 2 + 8 = k + 2 := by omega
  rw [h₇, h₈] at he
  have hm := (Scales.exponent_strictMono hτ S.one_le_mBase).monotone
    (show k - 9 + 2 ≤ k - 1 + 2 by omega)
  have hm' := mul_le_mul_of_nonpos_right (show
      (Scales.exponent (K.tau α) S.mBase (k - 9 + 2) : ℝ) ≤
        Scales.exponent (K.tau α) S.mBase (k - 1 + 2) by exact_mod_cast hm)
      (show -0.35 * K.tau α ≤ 0 by linarith only [hτ])
  have h₃ : (0 : ℝ) < 3 := by norm_num
  simp only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent,
    ← Real.rpow_natCast, ← Real.rpow_mul h₃.le, ← Real.rpow_add h₃]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [he, hm']

end IsotropicDrift.Construction

end
