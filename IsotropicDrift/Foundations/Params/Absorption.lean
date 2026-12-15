/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Foundations.Scales.Threshold

/-!
# Uniform absorption into powers of the scale

The generic inequalities in Appendix A use Entrance at stage (n).
-/

public section

namespace IsotropicDrift.ScaleParameters

variable {d : ℕ} (K : DimensionalConstants d) {α : ℝ}

private theorem mShifted_eq (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [mShifted, Scales.exponent, ih]

private theorem radius_eq (S : ScaleParameters K α) (n : ℕ) :
    S.r n = Scales.radius (K.tau α) S.mBase (n + 2) := by
  rw [r, m, Scales.radius, mShifted_eq]

private theorem ratio_eq (S : ScaleParameters K α) (n : ℕ) :
    S.bigL n = Scales.scaleRatio (K.tau α) S.mBase (n + 2) := by
  have hτ := K.tau_pos S.one_lt_alpha
  have hm : 0 < S.mBase := S.one_le_mBase
  have hle := (Scales.exponent_strictMono hτ hm).monotone (Nat.le_succ (n + 2))
  rw [bigL, radius_eq, radius_eq, Scales.radius, Scales.radius, Scales.scaleRatio,
    show n + 2 + 1 = n + 1 + 2 by omega]
  rw [div_eq_mul_inv]
  exact (pow_sub₀ (3 : ℝ) (by norm_num) hle).symm

private theorem absorption (hα : 1 < α) {B s : ℝ} (hB : 1 ≤ B) (hs : 0 < s)
    (F : ScaleParameters K α → ℕ → ℝ)
    (hF : ∀ (S : ScaleParameters K α) (n : ℕ),
      F S n ≤ B * (2 : ℝ) ^ (B * ((n : ℝ) + 10) ^ 2) * (S.m (n + 10) : ℝ) ^ B) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n, F S n ≤ S.r n ^ s := by
  obtain ⟨mbar, H⟩ := Scales.entrance_b (K.tau α) (K.tau_pos hα) K.tau_bounds.1
    B (min s 1) hB (lt_min hs zero_lt_one) (min_le_right _ _)
  refine ⟨mbar, fun S hS n => (hF S n).trans ?_⟩
  have h := (H S.mBase hS (n + 2)).1
  have he : (↑(n + 2) : ℝ) + 8 = (n : ℝ) + 10 := by push_cast; ring
  rw [he, ← S.radius_eq K] at h
  have hm : Scales.exponent (K.tau α) S.mBase (n + 2 + 10) = S.m (n + 10) := by
    rw [m, mShifted_eq]
  rw [hm] at h
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by unfold r; exact one_le_pow₀ (by norm_num)) (min_le_left _ _))

private theorem one_le_m_real (S : ScaleParameters K α) (n : ℕ) : (1 : ℝ) ≤ S.m n := by
  rw [m, mShifted_eq]
  exact_mod_cast S.one_le_mBase.trans ((Nat.le_add_right _ _).trans
    (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase (n + 2)))

/-- The bound (C\le r^s) from Appendix A. -/
theorem eventually_const_le_r_rpow (hα : 1 < α) (C : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n, C ≤ S.r n ^ s := by
  apply absorption K hα (le_max_left 1 C) hs (fun _ _ => C)
  intro S n
  have hB : 0 ≤ max 1 C := zero_le_one.trans (le_max_left _ _)
  have htwo : 1 ≤ (2 : ℝ) ^ (max 1 C * ((n : ℝ) + 10) ^ 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hm := Real.one_le_rpow (S.one_le_m_real K (n + 10)) hB
  exact (le_max_right _ _).trans
    ((le_mul_of_one_le_right hB htwo).trans (le_mul_of_one_le_right (by positivity) hm))

/-- The bound (C\le L^s) from Appendix A. -/
theorem eventually_const_le_bigL_rpow (hα : 1 < α) (C : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n, C ≤ S.bigL n ^ s := by
  have ht := K.tau_pos hα
  obtain ⟨M, H⟩ := eventually_const_le_r_rpow K hα C (mul_pos (half_pos ht) hs)
  refine ⟨max M 40, fun S hS n => (H S ((le_max_left _ _).trans hS) n).trans ?_⟩
  rw [Real.rpow_mul (by unfold r; positivity), ratio_eq]
  apply Real.rpow_le_rpow (Real.rpow_nonneg (by unfold r; positivity) _) _ hs.le
  rw [S.radius_eq K]
  exact ((Scales.entrance_a ht K.tau_bounds.1 ((le_max_right _ _).trans hS)).1 (n + 2)).1

/-- The bound for (2^{C(n+10)^2}) from Appendix A. -/
theorem eventually_two_rpow_stage_le_r_rpow (hα : 1 < α) (C : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) ≤ S.r n ^ s := by
  apply absorption K hα (le_max_left 1 C) hs
  intro S n
  have hB : 0 ≤ max 1 C := zero_le_one.trans (le_max_left _ _)
  have htwo := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) (sq_nonneg ((n : ℝ) + 10)))
  refine htwo.trans ((le_mul_of_one_le_left (by positivity) (le_max_left 1 C)).trans ?_)
  exact le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (S.one_le_m_real K (n + 10)) hB)

/-- Absorption of powers of (m_n), Appendix A. -/
theorem eventually_m_rpow_le_r_rpow (hα : 1 < α) (C : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      (S.m n : ℝ) ^ C ≤ S.r n ^ s := by
  apply absorption K hα (le_max_left 1 C) hs
  intro S n
  have hB : 0 ≤ max 1 C := zero_le_one.trans (le_max_left _ _)
  have hm : (S.m n : ℝ) ≤ S.m (n + 10) := by
    simp only [m, mShifted_eq]
    exact_mod_cast (Scales.exponent_strictMono (K.tau_pos hα) S.one_le_mBase).monotone
      (show n + 2 ≤ n + 10 + 2 by omega)
  refine (Real.rpow_le_rpow_of_exponent_le (S.one_le_m_real K n) (le_max_right 1 C)).trans ?_
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hm hB).trans ?_
  apply le_mul_of_one_le_left (by positivity)
  exact (le_max_left 1 C).trans
    (le_mul_of_one_le_right hB (Real.one_le_rpow (by norm_num) (by positivity)))

/-- Absorption of `Λ_n = C_d^(n+1)`, Appendix A. -/
theorem eventually_stage_pow_le_r_rpow (hα : 1 < α) (Cd : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      Cd ^ (n + 1) ≤ S.r n ^ s := by
  let B := Real.logb 2 (max 1 |Cd|)
  obtain ⟨M, H⟩ := eventually_two_rpow_stage_le_r_rpow K hα B hs
  refine ⟨M, fun S hS n => le_trans ?_ (H S hS n)⟩
  have hB : 0 ≤ B := Real.logb_nonneg (by norm_num) (le_max_left _ _)
  have hpow : max 1 |Cd| = (2 : ℝ) ^ B :=
    (Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))).symm
  calc
    _ ≤ |Cd| ^ (n + 1) := le_trans (le_abs_self _) (by rw [abs_pow])
    _ ≤ ((2 : ℝ) ^ B) ^ (n + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) ((le_max_right _ _).trans_eq hpow) _
    _ ≤ _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hB
      push_cast
      nlinarith only [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]

end IsotropicDrift.ScaleParameters

end
