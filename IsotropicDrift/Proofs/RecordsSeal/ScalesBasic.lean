/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# `p.records`, scales: the radii of the stages `n - 3, …, n + 1` (Section 13)

Lower bounds `r_n^{1 - 1.6τ} ≤ r_{n-3}` and `r_n^{1+τ/2} ≤ r_{n+1}` for the radii of successive stages.
-/

public section

open Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- `r_{n+1} ≥ r_n^{1+τ/2}` (`L_n ≥ r_n^{τ/2}`, Section 13). -/
theorem recordsSeal_r_succ_ge (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (n : ℕ) :
    S.r n ^ (1 + K.tau α / 2) ≤ S.r (n + 1) := by
  have h := (repair_entrance_ratio S hm n).1
  have hr := hierarchy_radius_pos S n
  have hL : S.bigL n = S.r (n + 1) / S.r n := rfl
  rw [hL, le_div_iff₀ hr] at h
  calc S.r n ^ (1 + K.tau α / 2) = S.r n ^ (K.tau α / 2) * S.r n := by
        rw [add_comm, Real.rpow_add hr, Real.rpow_one]
    _ ≤ _ := h

/-- `r_{n-3} ≥ r_n^{1 - 1.6τ}`, for a large base exponent (Section 13). -/
theorem recordsSeal_r_three_back (S : ScaleParameters K α)
    (hM : 35 / K.tau α ≤ (S.mBase : ℝ)) {n : ℕ} (hn : 3 ≤ n) :
    S.r n ^ (1 - 1.6 * K.tau α) ≤ S.r (n - 3) := by
  have ht := K.tau_pos S.one_lt_alpha
  have htm := K.tau_bounds (α := α) |>.1
  have h := (Scales.exponent_iterate (m₀ := S.mBase) ht.le (n - 3 + 2) 3 (by decide)).2
  rw [show n - 3 + 2 + 3 = n + 2 by omega] at h
  have h' : (S.m n : ℝ) < (1 + K.tau α / 2) ^ 3 * (S.m (n - 3) : ℝ) + 3.1 := by
    have h2 : (S.m n : ℝ) < (1 + K.tau α / 2) ^ 3 * (S.m (n - 3) : ℝ) +
        ((3 : ℕ) : ℝ) * (1 + K.tau α / 2) ^ (3 - 1) := by
      simpa only [ScaleParameters.m, mShifted_eq_exponent] using h
    have hc : ((3 : ℕ) : ℝ) * (1 + K.tau α / 2) ^ (3 - 1) ≤ 3.1 := by
      norm_num
      nlinarith only [htm, ht]
    linarith only [h2, hc]
  have hmn : (S.mBase : ℝ) ≤ S.m n := by
    have := Scales.base_add_le_exponent ht S.one_le_mBase (n + 2)
    rw [ScaleParameters.m, mShifted_eq_exponent]
    exact_mod_cast (Nat.le_add_right _ _).trans this
  have hq : (1 - 1.6 * K.tau α) * (1 + K.tau α / 2) ^ 3 ≤ 1 - 0.1 * K.tau α := by
    nlinarith only [pow_nonneg ht.le 2, pow_nonneg ht.le 3, pow_nonneg ht.le 4, htm, ht]
  simp only [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hx : 35 ≤ K.tau α * S.mBase := by
    have := mul_le_mul_of_nonneg_left hM ht.le
    rwa [mul_div_cancel₀ _ ht.ne'] at this
  have hp : 0 < (1 + K.tau α / 2) ^ 3 := by positivity
  rw [mul_comm]
  have key : (1 - 1.6 * K.tau α) * (S.m n : ℝ) * (1 + K.tau α / 2) ^ 3 ≤
      (S.m (n - 3) : ℝ) * (1 + K.tau α / 2) ^ 3 := by
    have e1 : (1 - 1.6 * K.tau α) * (S.m n : ℝ) * (1 + K.tau α / 2) ^ 3 ≤
        (1 - 0.1 * K.tau α) * (S.m n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (S.m n))
      linarith only [this]
    have e2 : 0.1 * K.tau α * (S.m n : ℝ) ≥ 3.1 := by
      have := mul_le_mul_of_nonneg_left hmn ht.le
      nlinarith only [this, hx]
    linarith only [e1, e2, h']
  exact le_of_mul_le_mul_right key hp

end IsotropicDrift.Construction.RecordsSeal

end
