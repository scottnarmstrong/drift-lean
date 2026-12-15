/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.ScaleParametersStage
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Basic

/-! The maximal eligible stage and its radius bounds (Section 3,
Section 15). -/

public section

namespace IsotropicDrift.MainDeduction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem shifted_eq (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ScaleParameters.mShifted, Scales.exponent, ih]

private theorem exponent_strictMono (S : ScaleParameters K α) : StrictMono S.m := by
  intro i j hij
  simpa only [ScaleParameters.m, shifted_eq] using
    Scales.exponent_strictMono (K.tau_pos S.one_lt_alpha) S.one_le_mBase
      (Nat.add_lt_add_right hij 2)

private theorem exponent_ge_index (S : ScaleParameters K α) (n : ℕ) : n ≤ S.m n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (exponent_strictMono S (Nat.lt_succ_self n)))

private theorem exponent_step (S : ScaleParameters K α) (n : ℕ) :
    (S.m (n + 1) : ℝ) < (1 + K.tau α / 2) * S.m n + 1 := by
  simpa only [ScaleParameters.m, shifted_eq, Nat.add_right_comm n 1 2] using
    (Scales.exponent_step_bounds (m₀ := S.mBase) (K.tau_pos S.one_lt_alpha).le (n + 2)).2

private theorem exponent_lower {τ q x y : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ < 1)
    (hx : 1 ≤ (τ * (1 - τ) / 4) * x)
    (hsucc : y ≤ (1 + τ / 2) * x + 1) (hmax : (1 - τ / 4) * q < y) :
    (1 - τ) * q ≤ x := by
  have hc : 0 < 1 - τ / 4 := by linarith only [hτ₁]
  have h₁ : y ≤ (1 - τ / 4) * ((1 + τ) * x) := by
    calc
      y ≤ (1 + τ / 2) * x + 1 := hsucc
      _ ≤ (1 + τ / 2) * x + (τ * (1 - τ) / 4) * x := add_le_add_right hx _
      _ = _ := by ring
  have h₂ := le_of_mul_le_mul_left (hmax.le.trans h₁) hc
  have hn : 0 ≤ 1 - τ := by linarith only [hτ₁]
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_right (zero_le_one.trans hx) (by positivity)
  calc
    (1 - τ) * q ≤ (1 - τ) * ((1 + τ) * x) := mul_le_mul_of_nonneg_left h₂ hn
    _ = (1 - τ ^ 2) * x := by ring
    _ ≤ x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 (sq_nonneg τ)) hx'

/-- At sufficiently large triadic scales, the stage is the last eligible one
and its radius satisfies the two bounds of Section 3. -/
theorem stage_bounds (S : ScaleParameters K α) :
    ∃ R₀ : ℝ, ∀ m : ℕ, R₀ ≤ (3 : ℝ) ^ m →
      (S.m (S.stage m) : ℝ) ≤ (1 - K.tau α / 4) * m ∧
      (∀ j : ℕ, (S.m j : ℝ) ≤ (1 - K.tau α / 4) * m → j ≤ S.stage m) ∧
      (3 : ℝ) ^ ((1 - K.tau α) * m) ≤ S.r (S.stage m) ∧
      S.r (S.stage m) ≤ (3 : ℝ) ^ ((1 - K.tau α / 4) * m) := by
  let τ := K.tau α
  have hτ : 0 < τ := K.tau_pos S.one_lt_alpha
  have hτ₁ : τ < 1 := K.tau_bounds.1.trans_lt (by norm_num)
  have hc : 0 < τ * (1 - τ) / 4 := by positivity
  have hcut : 0 < 1 - τ / 4 := by linarith only [hτ₁]
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (τ * (1 - τ) / 4))
  obtain ⟨M, hM⟩ := exists_nat_gt ((S.m j : ℝ) / (1 - τ / 4))
  refine ⟨(3 : ℝ) ^ M, fun m hm => ?_⟩
  have hMm := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp hm
  let T : Set ℕ := {i | (S.m i : ℝ) ≤ (1 - τ / 4) * m}
  have hjT : j ∈ T := by
    change (S.m j : ℝ) ≤ (1 - τ / 4) * m
    rw [mul_comm]
    exact ((div_lt_iff₀ hcut).mp hM).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hMm) hcut.le)
  have hT : BddAbove T := by
    obtain ⟨B, hB⟩ := exists_nat_gt ((1 - τ / 4) * m)
    refine ⟨B, fun i hi => ?_⟩
    have hidx : (i : ℝ) ≤ S.m i := by exact_mod_cast exponent_ge_index S i
    exact_mod_cast (hidx.trans ((show (S.m i : ℝ) ≤ _ from hi).trans hB.le))
  have hel : S.stage m ∈ T := Nat.sSup_mem ⟨j, hjT⟩ hT
  have hmax : ∀ i ∈ T, i ≤ S.stage m := fun _ hi => le_csSup hT hi
  have hnext : (1 - τ / 4) * m < S.m (S.stage m + 1) := by
    apply lt_of_not_ge
    intro hn
    exact Nat.not_succ_le_self _ (hmax _ hn)
  have hj' : (j : ℝ) ≤ S.m (S.stage m) := by
    exact_mod_cast (exponent_ge_index S j).trans ((exponent_strictMono S).monotone (hmax j hjT))
  have hlarge : 1 ≤ (τ * (1 - τ) / 4) * S.m (S.stage m) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hc).mp (hj.trans_le hj')).le
  have hlo := exponent_lower hτ hτ₁ hlarge (exponent_step S _).le hnext
  have hhi : (S.m (S.stage m) : ℝ) ≤ (1 - τ / 4) * m := hel
  refine ⟨hhi, hmax, ?_, ?_⟩
  all_goals rw [ScaleParameters.r, ← Real.rpow_natCast]
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hhi

end IsotropicDrift.MainDeduction

end
