/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Products ordered by root generation

The finite telescoping identity for the weights of Section 11.
-/

public section

namespace IsotropicDrift.Foundations.PatchCore

variable {ι : Type*} [DecidableEq ι]

/-- At a point where cutoffs of distinct holes of the same generation
have zero product, the generation-ordered weights in Section 11 sum
to one minus the product of the complementary cutoffs (Section 11). -/
theorem prod_one_sub_eq_one_sub_sum_generation_weights (s : Finset ι)
    (k : ι → ℕ) (ζ : ι → ℝ)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → k i = k j → ζ i * ζ j = 0) :
    (∏ i ∈ s, (1 - ζ i)) =
      1 - ∑ i ∈ s, ζ i * ∏ j ∈ s.filter (fun j => k i < k j), (1 - ζ j) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp only [hs, Finset.prod_empty, Finset.sum_empty, sub_zero]
    obtain ⟨m, hm, hmax⟩ := s.exists_max_image k hs
    let t := s.erase m
    have hmt : m ∉ t := Finset.notMem_erase _ _
    have hts : t ⊂ s := Finset.erase_ssubset hm
    have hin : insert m t = s := Finset.insert_erase hm
    have ht := ih t hts (fun i hi j hj hne heq =>
      hdis i (hts.le hi) j (hts.le hj) hne heq)
    have hfilM : s.filter (fun j => k m < k j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact (not_lt_of_ge (hmax j (Finset.mem_filter.mp hj).1)) (Finset.mem_filter.mp hj).2
    have hterm (i : ι) (hi : i ∈ t) :
        ζ i * (∏ j ∈ s.filter (fun j => k i < k j), (1 - ζ j)) =
          (1 - ζ m) * (ζ i * ∏ j ∈ t.filter (fun j => k i < k j), (1 - ζ j)) := by
      have hms : m ∉ t.filter (fun j => k i < k j) := fun h =>
        hmt (Finset.mem_filter.mp h).1
      rw [← hin, Finset.filter_insert]
      by_cases hik : k i < k m
      · rw [ite_eq_left hik, Finset.prod_insert hms]
        ring
      · rw [ite_eq_right hik]
        have heq := (hmax i (hts.le hi)).antisymm (le_of_not_gt hik)
        have hne : i ≠ m := fun e => hmt (e ▸ hi)
        have hz := hdis m hm i (hts.le hi) hne.symm heq.symm
        rw [sub_mul, one_mul, ← mul_assoc, hz, zero_mul, sub_zero]
    have hsSum :
        (∑ i ∈ s, ζ i * ∏ j ∈ s.filter (fun j => k i < k j), (1 - ζ j)) =
          ζ m + (1 - ζ m) *
            (∑ i ∈ t, ζ i * ∏ j ∈ t.filter (fun j => k i < k j), (1 - ζ j)) := by
      conv_lhs => arg 1; rw [← hin]
      rw [Finset.sum_insert hmt, hfilM, Finset.prod_empty, mul_one, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl hterm
    rw [hsSum]
    conv_lhs => rw [← hin, Finset.prod_insert hmt]
    rw [ht]
    ring

omit [DecidableEq ι] in
/-- The weights in Section 11 are nonnegative for cutoffs in `[0,1]`. -/
theorem generation_weight_nonneg (s : Finset ι) (k : ι → ℕ) (ζ : ι → ℝ)
    (hζ : ∀ i ∈ s, 0 ≤ ζ i ∧ ζ i ≤ 1) {i : ι} (hi : i ∈ s) :
    0 ≤ ζ i * ∏ j ∈ s.filter (fun j => k i < k j), (1 - ζ j) :=
  mul_nonneg (hζ i hi).1
    (Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hζ j (Finset.mem_filter.mp hj).1).2)

end IsotropicDrift.Foundations.PatchCore
