/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
import IsotropicDrift.Foundations.Params.Exponents

/-!
# Graph node `e.scales#caps`

Section 3: each cap `N_j = ⌈c_♯ m_{j+1}⌉` used at stage `n` is at most `C(d) m_n`.
The indices used at stage `n` go up to `N_{n+12}`.

The constant here is absolute: `N_j ≤ 3^{13} m_n` for every `j ≤ n + 12`, for every base
exponent `m_{-2} ≥ 1`, every `α > 1` and all dimensional constants.  It rests on `c_♯ ≤ 1` and
`m_{n+1} ≤ 3 m_n`.
-/

public section

namespace IsotropicDrift.GraphNodes

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- `c_♯ ≤ 1` for `α > 1`. -/
theorem graphNode_cSharp_le_one (K : DimensionalConstants d) (hα : 1 < α) :
    K.cSharp α ≤ 1 := by
  have ht := K.tau_pos hα
  have ht' := K.tau_bounds (α := α) |>.1
  have hr : 0 ≤ K.rSep := le_trans (by rw [cRad]; positivity) K.rSep_ge
  have hlog : 1 ≤ Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [K.two_le_cShell, hr]),
      Real.rpow_one]
    linarith only [K.two_le_cShell, hr]
  have hden : 1 ≤ (3 : ℝ) ^ d * Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hlog
  unfold DimensionalConstants.cSharp
  refine (div_le_self (div_nonneg ht.le (by norm_num)) hden).trans ?_
  rw [div_le_one (by norm_num)]
  exact ht'.trans (by norm_num)

private theorem graphNode_mShifted_pos (S : ScaleParameters K α) (j : ℕ) :
    1 ≤ S.mShifted j := by
  induction j with
  | zero => exact S.one_le_mBase
  | succ j ih =>
    have ht := K.tau_pos S.one_lt_alpha
    rw [ScaleParameters.mShifted]
    refine Nat.one_le_ceil_iff.mpr (mul_pos (by linarith only [ht]) ?_)
    exact_mod_cast ih

private theorem graphNode_mShifted_succ_le (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted (j + 1) ≤ 3 * S.mShifted j := by
  have ht' := K.tau_bounds (α := α) |>.1
  rw [ScaleParameters.mShifted]
  refine Nat.ceil_le.mpr ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith only [ht']) (Nat.cast_nonneg _)

private theorem graphNode_mShifted_le_succ (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted j ≤ S.mShifted (j + 1) := by
  have ht := K.tau_pos S.one_lt_alpha
  rw [ScaleParameters.mShifted]
  exact_mod_cast le_trans (le_mul_of_one_le_left (Nat.cast_nonneg (S.mShifted j))
    (show (1 : ℝ) ≤ 1 + K.tau α / 2 by linarith only [ht])) (Nat.le_ceil _)

/-- The stage exponents are positive. -/
theorem graphNode_one_le_m (S : ScaleParameters K α) (n : ℕ) : 1 ≤ S.m n :=
  graphNode_mShifted_pos S (n + 2)

/-- `m_{n+k} ≤ 3^k m_n`. -/
theorem graphNode_m_add_le (S : ScaleParameters K α) (n k : ℕ) :
    S.m (n + k) ≤ 3 ^ k * S.m n := by
  induction k with
  | zero => rw [pow_zero, one_mul, Nat.add_zero]
  | succ k ih =>
    have h : S.m (n + k + 1) ≤ 3 * S.m (n + k) := by
      change S.mShifted (n + k + 1 + 2) ≤ 3 * S.mShifted (n + k + 2)
      rw [show n + k + 1 + 2 = n + k + 2 + 1 by omega]
      exact graphNode_mShifted_succ_le S _
    rw [← Nat.add_assoc, pow_succ', Nat.mul_assoc]
    exact h.trans (Nat.mul_le_mul_left 3 ih)

/-- `N_j ≤ 3^{k+1} m_n` for every `j ≤ n + k`. -/
theorem graphNode_capN_le (S : ScaleParameters K α) {n k j : ℕ} (hj : j ≤ n + k) :
    S.capN j ≤ 3 ^ (k + 1) * S.m n := by
  have hmono : Monotone S.m := monotone_nat_of_le_succ fun i => by
    change S.mShifted (i + 2) ≤ S.mShifted (i + 1 + 2)
    rw [show i + 1 + 2 = i + 2 + 1 by omega]
    exact graphNode_mShifted_le_succ S _
  have hcap : S.capN j ≤ S.m (j + 1) := by
    unfold ScaleParameters.capN
    refine Nat.ceil_le.mpr ?_
    exact mul_le_of_le_one_left (Nat.cast_nonneg _)
      (graphNode_cSharp_le_one K S.one_lt_alpha)
  refine hcap.trans ((hmono (show j + 1 ≤ n + (k + 1) by omega)).trans ?_)
  exact graphNode_m_add_le S n (k + 1)

/-- **`e.scales#caps`** (Section 3): there is `C(d)` with `N_j ≤ C(d) m_n` for every
cap used at stage `n` (indices `j ≤ n + 12`), uniformly in `α` and the scales. -/
theorem graphNode_e_scales_caps (d : ℕ) :
    ∃ C : ℕ, ∀ (K : DimensionalConstants d) (α : ℝ) (S : ScaleParameters K α) (n j : ℕ),
      j ≤ n + 12 → S.capN j ≤ C * S.m n :=
  ⟨3 ^ 13, fun _ _ S _ _ hj => graphNode_capN_le S hj⟩

end IsotropicDrift.GraphNodes

end
