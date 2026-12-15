/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Constants
import IsotropicDrift.Foundations.Params.Caps
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Basic
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Window
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary comparisons of the scales `r_n = 3^{m_n}` with a few steps shifted

`m_{n+k} < (1 + τ/2)^k m_n + k (1 + τ/2)^{k-1}` and the consequences for `r_n`: lower bounds
of `r_{n-3}` and `r_{n-1}` in terms of `r_n`.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

theorem recordsBuild_scale_m_mono (S : ScaleParameters K α) : Monotone S.m := by
  intro i j hij
  simp only [ScaleParameters.m, mShifted_eq_exponent]
  exact (Scales.exponent_strictMono (K.tau_pos S.one_lt_alpha) S.one_le_mBase).monotone
    (Nat.add_le_add_right hij 2)

theorem recordsBuild_scale_base_le_m (S : ScaleParameters K α) (n : ℕ) : S.mBase ≤ S.m n := by
  rw [ScaleParameters.m, mShifted_eq_exponent]
  exact (Nat.le_add_right _ _).trans
    (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase (n + 2))

/-- `r_n^s = 3^{s m_n}`. -/
theorem recordsBuild_scale_r_rpow (S : ScaleParameters K α) (n : ℕ) (s : ℝ) :
    S.r n ^ s = (3 : ℝ) ^ ((S.m n : ℝ) * s) := by
  unfold ScaleParameters.r
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

theorem recordsBuild_scale_r_eq (S : ScaleParameters K α) (n : ℕ) : S.r n = (3 : ℝ) ^ (S.m n : ℝ) := by
  have := recordsBuild_scale_r_rpow S n 1
  rwa [Real.rpow_one, mul_one] at this

/-- `m_{n+k} < (1 + τ/2)^k m_n + k (1 + τ/2)^{k-1}`. -/
theorem recordsBuild_scale_m_iterate (S : ScaleParameters K α) (n k : ℕ) (hk : 0 < k) :
    (S.m (n + k) : ℝ) < (1 + K.tau α / 2) ^ k * S.m n + k * (1 + K.tau α / 2) ^ (k - 1) := by
  have ht := K.tau_pos S.one_lt_alpha
  have h := (Scales.exponent_iterate (m₀ := S.mBase) ht.le (n + 2) k hk).2
  rw [show n + 2 + k = n + k + 2 by omega] at h
  simpa only [ScaleParameters.m, mShifted_eq_exponent] using h

theorem recordsBuild_scale_m_step (S : ScaleParameters K α) (n : ℕ) :
    (1 + K.tau α / 2) * (S.m n : ℝ) ≤ S.m (n + 1) := by
  have ht := K.tau_pos S.one_lt_alpha
  have h := (Scales.exponent_step_bounds (m₀ := S.mBase) ht.le (n + 2)).1
  simpa only [ScaleParameters.m, mShifted_eq_exponent] using h

theorem recordsBuild_scale_m_step_lt (S : ScaleParameters K α) (n : ℕ) :
    (S.m (n + 1) : ℝ) < (1 + K.tau α / 2) * S.m n + 1 := by
  have ht := K.tau_pos S.one_lt_alpha
  have h := (Scales.exponent_step_bounds (m₀ := S.mBase) ht.le (n + 2)).2
  simpa only [ScaleParameters.m, mShifted_eq_exponent] using h

/-- Three steps back: `r_n^{1 - 1.6τ} ≤ 3^{3.1} r_{n-3}`. -/
theorem recordsBuild_scale_three_back (S : ScaleParameters K α) {n : ℕ} (hn : 3 ≤ n) :
    S.r n ^ (1 - 1.6 * K.tau α) ≤ (3 : ℝ) ^ (3.1 : ℝ) * S.r (n - 3) := by
  have ht := K.tau_pos S.one_lt_alpha
  have htm := hierarchy_tau_le (K := K) (α := α)
  have h := recordsBuild_scale_m_iterate S (n - 3) 3 (by norm_num)
  rw [show n - 3 + 3 = n by omega] at h
  rw [recordsBuild_scale_r_rpow, recordsBuild_scale_r_eq S (n - 3), ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  set τ := K.tau α
  have hm0 : (0 : ℝ) ≤ S.m (n - 3) := Nat.cast_nonneg _
  have h1 : (1 - 1.6 * τ) * (1 + τ / 2) ^ 3 ≤ 1 := by
    have : (1 - 1.6 * τ) * (1 + τ / 2) ^ 3 =
        1 - 0.1 * τ - 1.65 * τ ^ 2 - 1.075 * τ ^ 3 - 0.2 * τ ^ 4 := by ring
    rw [this]
    nlinarith only [ht, pow_pos ht 2, pow_pos ht 3, pow_pos ht 4]
  have h2 : (1 + τ / 2) ^ (3 - 1) ≤ 1.01 ^ 2 := by
    norm_num
    nlinarith only [ht, htm]
  have hc : 0 ≤ 1 - 1.6 * τ := by linarith only [htm]
  have h3 := mul_le_mul_of_nonneg_left h.le hc
  have h4 := mul_le_mul_of_nonneg_right h1 hm0
  norm_num at h h2 ⊢
  nlinarith only [h3, h4, h2, h, hc, ht, htm]

/-- One step back, for the expanded radii of the old labels: `r_{n-1}^{-2.25τ} r_n ≤ r_n^{1-1.98τ}`. -/
theorem recordsBuild_scale_old_radius_le (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) {n : ℕ} (hn : 1 ≤ n) :
    S.r (n - 1) ^ (-(2.25 * K.tau α)) * S.r n ≤ S.r n ^ (1 - 1.98 * K.tau α) := by
  have ht := K.tau_pos S.one_lt_alpha
  have htm := hierarchy_tau_le (K := K) (α := α)
  have hu := recordsBuild_scale_m_iterate S (n - 1) 1 (by norm_num)
  rw [show n - 1 + 1 = n by omega] at hu
  have hm' : (40 : ℝ) ≤ S.m (n - 1) := by exact_mod_cast hm.trans (recordsBuild_scale_base_le_m S _)
  have hc : (S.m n : ℝ) ≤ 1.1 * S.m (n - 1) := by
    have hh := mul_le_mul_of_nonneg_right (show 1 + K.tau α / 2 ≤ 1.01 by
      linarith only [htm]) (Nat.cast_nonneg (α := ℝ) (S.m (n - 1)))
    norm_num at hu
    linarith only [hu, hm', hh]
  rw [recordsBuild_scale_r_rpow, recordsBuild_scale_r_rpow, recordsBuild_scale_r_eq S n, ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1.98 * K.tau α by positivity)
  have hp := mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) (S.m (n - 1)))
  nlinarith only [hh, hp]

end IsotropicDrift.Construction

end
