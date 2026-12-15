/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The Neumann iteration

The fixed-point step in Section 11 with the paper's factor of 4/3.
-/

public section

namespace IsotropicDrift.Foundations.PatchCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- For an operator of norm at most one quarter, the series of iterates is
the unique solution of the fixed-point equation in Section 11.
Its norm is at most 4/3 times the norm of the initial datum. -/
theorem neumann_series_fixed_point (S : E →L[ℝ] E) (hS : ‖S‖ ≤ 1 / 4) (v : E) :
    let F := ∑' k : ℕ, (S ^ k) v
    F = v + S F ∧ ‖F‖ ≤ (4 / 3 : ℝ) * ‖v‖ ∧
      ∀ G : E, G = v + S G → G = F := by
  have hlt : ‖S‖ < 1 := hS.trans_lt (by norm_num)
  let T : E →L[ℝ] E := ∑' k : ℕ, S ^ k
  have hsum : (∑' k : ℕ, (S ^ k) v) = T v :=
    ((ContinuousLinearMap.apply ℝ E v).map_tsum
      (summable_geometric_of_norm_lt_one hlt)).symm
  have hleft : (1 - S) * T = 1 := mul_neg_geom_series S hlt
  have hright : T * (1 - S) = 1 := geom_series_mul_neg S hlt
  dsimp only
  rw [hsum]
  refine ⟨?_, ?_, ?_⟩
  · have he := congrArg (fun A : E →L[ℝ] E => A v) hleft
    change T v - S (T v) = v at he
    exact (sub_eq_iff_eq_add.mp he)
  · have hinv : (1 - ‖S‖)⁻¹ ≤ (4 / 3 : ℝ) := by
      have hpos : 0 < 1 - ‖S‖ := sub_pos.mpr hlt
      apply (inv_le_iff_one_le_mul₀ hpos).2
      have h : (3 / 4 : ℝ) ≤ 1 - ‖S‖ := by
        exact (sub_le_sub_left hS 1).trans_eq' (by norm_num)
      calc
        1 = (4 / 3 : ℝ) * (3 / 4) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
    have hT : ‖T‖ ≤ (4 / 3 : ℝ) := by
      have h₁ : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      exact (tsum_geometric_le_of_norm_lt_one S hlt).trans
        ((add_le_add (sub_nonpos.mpr h₁) hinv).trans_eq (zero_add _))
    exact (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg v))
  · intro G hG
    have he := congrArg (fun A : E →L[ℝ] E => A G) hright
    change T (G - S G) = G at he
    rw [show G - S G = v from sub_eq_iff_eq_add.mpr hG] at he
    exact he.symm

end IsotropicDrift.Foundations.PatchCore
