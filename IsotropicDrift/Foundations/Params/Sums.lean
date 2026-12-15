/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Geometric tail bounds for Appendix A

Reindexing the sum over generations starting at nine makes its radius index start at zero.
-/

public section

namespace IsotropicDrift.ScaleParameters

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}
variable (S : ScaleParameters K α)

private theorem mShifted_eq_exponent (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [mShifted, Scales.exponent, ih]

/-- The geometric majorant from Appendix A, with (k = n + 9). -/
theorem tsum_r_rpow_neg_le {s : ℝ} (hs : 0 < s) :
    (∑' n : ℕ, S.r n ^ (-s)) ≤
      (3 : ℝ) ^ (-(S.mBase : ℝ) * s) / (1 - (3 : ℝ) ^ (-s)) := by
  have hb : (0 : ℝ) < 3 := by norm_num
  have hq : (3 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)
  have hsum := (hasSum_geometric_of_lt_one (Real.rpow_nonneg hb.le _) hq).mul_left
    ((3 : ℝ) ^ (-(S.mBase : ℝ) * s))
  have hle (n : ℕ) :
      S.r n ^ (-s) ≤ (3 : ℝ) ^ (-(S.mBase : ℝ) * s) * ((3 : ℝ) ^ (-s)) ^ n := by
    have hm : S.mBase + n ≤ S.m n := by
      unfold m
      rw [S.mShifted_eq_exponent]
      exact (Nat.add_le_add_left (Nat.le_add_right n 2) _).trans
        (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha)
          (Nat.one_le_iff_ne_zero.mp S.one_le_mBase |> Nat.pos_of_ne_zero) (n + 2))
    have hm' : (S.mBase : ℝ) + n ≤ S.m n := by exact_mod_cast hm
    rw [r, ← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hb.le, ← Real.rpow_add hb]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h := mul_le_mul_of_nonpos_right hm' (neg_nonpos.mpr hs.le)
    linarith only [h]
  have hp (n : ℕ) : 0 ≤ S.r n ^ (-s) := Real.rpow_nonneg (by unfold r; positivity) _
  rw [div_eq_mul_inv, ← hsum.tsum_eq]
  exact (Summable.of_nonneg_of_le hp hle hsum.summable).tsum_le_tsum hle hsum.summable

/-- The two sums in Appendix A, with the majorant in the paper. -/
theorem tsum_generation_bounds (hd : 3 ≤ d) :
    (∑' n : ℕ, S.r n ^ (-(K.tau α / 16))) ≤
      (3 : ℝ) ^ (-(S.mBase : ℝ) * (K.tau α / 16)) /
        (1 - (3 : ℝ) ^ (-(K.tau α / 16))) ∧
    (∑' n : ℕ, S.r n ^ (-((d : ℝ) * K.tau α / 8))) ≤
      (3 : ℝ) ^ (-(S.mBase : ℝ) * ((d : ℝ) * K.tau α / 8)) /
        (1 - (3 : ℝ) ^ (-((d : ℝ) * K.tau α / 8))) := by
  have ht := K.tau_pos S.one_lt_alpha
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact ⟨S.tsum_r_rpow_neg_le (by positivity), S.tsum_r_rpow_neg_le (by positivity)⟩

end IsotropicDrift.ScaleParameters

end
