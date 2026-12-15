/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Merge.Retained
import IsotropicDrift.Proofs.Merge.Isolation

/-!
# Termination, uniqueness and regularity of the merge

An edge in the family after `j` rounds has an endpoint of weight at least `j + 1`.
After the first round all weights are at most the cap, and an isolated family is stable.
-/

public section

namespace IsotropicDrift.Construction

open Set

variable {d : ℕ} {ι : Type*} {D u : ℝ} {W : ℕ} {F G : Set (MBall d ι)}

theorem mergeRoundsFn_input (hD : 1 ≤ D) (hF : IsMergeInput u F) (j : ℕ) :
    IsMergeInput ((4 * D + 4) ^ (W - 1) * u) (mergeRoundsFn D W F j) ∧
      (∀ B ∈ mergeRoundsFn D W F j, B.radius ≤ (4 * D + 4) ^ (B.weight - 1) * u) := by
  have hk : 1 ≤ 4 * D + 4 := by linarith only [hD]
  have first_le (B : MBall d ι) (hB : B ∈ F) (k : ℕ) :
      B.radius ≤ (4 * D + 4) ^ k * u := by
    have h := hF.1 B hB
    calc
      _ ≤ u := h.2.1
      _ = 1 * u := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ hk) (h.1.trans h.2.1)
  induction j with
  | zero =>
    exact ⟨⟨fun B hB => ⟨(hF.1 B hB).1, first_le B hB _, (hF.1 B hB).2.2⟩, hF.2⟩,
      fun B hB => first_le B hB _⟩
  | succ j ih =>
    exact ⟨mergeRound_isMergeInput hD ih.1 ih.2,
      fun B hB => (mergeRound_retained_bounds hD ih.1 ih.2 (M := B) (W := W) hB).2.2.2.1⟩

theorem mergeRoundsFn_retained (hD : 1 ≤ D) (hF : IsMergeInput u F) (j : ℕ) :
    ∀ B ∈ mergeRoundsFn D W F (j + 1), 1 ≤ B.weight ∧ B.weight ≤ W ∧
      B.radius ≤ (4 * D + 4) ^ (B.weight - 1) * u := by
  intro B hB
  have h := mergeRoundsFn_input (W := W) hD hF j
  exact ⟨(mergeRound_retained_bounds hD h.1 h.2 (W := W) (M := B) hB).2.1,
    (mergeRound_retained_bounds hD h.1 h.2 (W := W) (M := B) hB).2.2.1,
    (mergeRoundsFn_input (W := W) hD hF (j + 1)).2 B hB⟩

theorem mergeRoundsFn_add (j k : ℕ) :
    mergeRoundsFn D W F (j + k) = mergeRoundsFn D W (mergeRoundsFn D W F j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change mergeRoundSet D W (mergeRoundsFn D W F (j + k)) =
      mergeRoundSet D W (mergeRoundsFn D W (mergeRoundsFn D W F j) k)
    rw [ih]

theorem MergeRounds.eq_mergeRoundsFn {j : ℕ} (h : MergeRounds D W j F G) :
    G = mergeRoundsFn D W F j := by
  induction j generalizing F with
  | zero => exact h
  | succ j ih =>
    obtain ⟨F₁, h₁, ht⟩ := h
    rw [ih ht, h₁.2]
    rw [Nat.add_comm j 1]
    exact (mergeRoundsFn_add (D := D) (W := W) (F := F) 1 j).symm

private theorem mergeRounds_of_roundsFn (hD : 1 ≤ D) (hF : IsMergeInput u F) (j k : ℕ) :
    MergeRounds D W k (mergeRoundsFn D W F j) (mergeRoundsFn D W F (j + k)) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    refine ⟨mergeRoundsFn D W F (j + 1), ?_, ?_⟩
    · exact mergeRoundSet_isMergeRound (zero_le_one.trans hD) (mergeRoundsFn_input (W := W) hD hF j).1
    · simpa only [show j + 1 + k = j + (k + 1) by omega] using ih (j + 1)

theorem mergeRounds_mergeRoundsFn (hD : 1 ≤ D) (hF : IsMergeInput u F) (j : ℕ) :
    MergeRounds D W j F (mergeRoundsFn D W F j) := by
  have h := mergeRounds_of_roundsFn (D := D) (W := W) hD hF 0 j
  rw [Nat.zero_add] at h
  exact h

private theorem mergeRoundSet_eq_of_isolated (hisol : IsIsolated D F)
    (hw : ∀ B ∈ F, B.weight ≤ W) : mergeRoundSet D W F = F := by
  classical
  have hsingle (B : MBall d ι) (hB : B ∈ F) : joinComponent D F B = {B} :=
    joinComponent_eq_singleton_of_no_edges fun _ hA _ hC hn =>
      hisol (joinComponent_subset hB hA) (joinComponent_subset hB hC) hn
  ext M
  constructor
  · rintro ⟨B, hB, _, ⟨_, rfl⟩ | ⟨hN, _⟩⟩
    · exact hB
    · exact (not_nontrivial_singleton (hsingle B hB ▸ hN)).elim
  · intro hM
    refine ⟨M, hM, ?_, Or.inl ⟨hsingle M hM, rfl⟩⟩
    rintro ⟨s, hs, hc⟩
    rw [hsingle M hM] at hs
    have hsub : s ⊆ {M} := fun B hB => Finset.mem_singleton.mpr (mem_singleton_iff.mp (hs hB))
    have h := Finset.sum_le_sum_of_subset (f := MBall.weight) hsub
    rw [Finset.sum_singleton] at h
    exact (not_lt_of_ge (h.trans (hw M hM))) hc

private theorem mergeRoundsFn_stable {j : ℕ} (hj : 1 ≤ j) (hD : 1 ≤ D)
    (hF : IsMergeInput u F) (hi : IsIsolated D (mergeRoundsFn D W F j)) (k : ℕ) :
    mergeRoundsFn D W F (j + k) = mergeRoundsFn D W F j := by
  have hw : ∀ B ∈ mergeRoundsFn D W F j, B.weight ≤ W := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact fun B hB => (mergeRoundsFn_retained hD hF i B hB).2.1
  induction k with
  | zero => rfl
  | succ k ih =>
    change mergeRoundSet D W (mergeRoundsFn D W F (j + k)) = _
    rw [ih, mergeRoundSet_eq_of_isolated hi hw]

/-- The merge exists and is unique (Section 13). -/
theorem ballMerge_existsUnique (D : ℝ) (hD : 1 ≤ D) (W : ℕ) (u : ℝ) (F : Set (MBall d ι))
    (hF : IsMergeInput u F) : ∃! G : Set (MBall d ι), IsBallMerge D W F G := by
  let m := max 1 W
  have hm : 1 ≤ m := le_max_left _ _
  have hi := mergeRoundsFn_isolated_of_pos_weight (D := D) (W := W) (fun B hB => (hF.1 B hB).2.2.1)
  refine ⟨mergeRoundsFn D W F m, ⟨m, hm, mergeRounds_mergeRoundsFn hD hF m, hi⟩, ?_⟩
  rintro G ⟨j, hj, hr, his⟩
  have he := hr.eq_mergeRoundsFn
  rw [he] at his ⊢
  by_cases hjm : j ≤ m
  · have h := mergeRoundsFn_stable hj hD hF his (m - j)
    rw [Nat.add_sub_of_le hjm] at h
    exact h.symm
  · have h := mergeRoundsFn_stable hm hD hF hi (j - m)
    rwa [Nat.add_sub_of_le (by omega : m ≤ j)] at h

theorem ballMerge_eq_mergeRoundsFn (hD : 1 ≤ D) (hF : IsMergeInput u F)
    (h : IsBallMerge D W F G) : G = mergeRoundsFn D W F (max 1 W) :=
  (ballMerge_existsUnique D hD W u F hF).unique h
    ⟨max 1 W, le_max_left _ _, mergeRounds_mergeRoundsFn hD hF _, mergeRoundsFn_isolated_of_pos_weight (fun B hB => (hF.1 B hB).2.2.1)⟩

theorem mergeOutput_isBallMerge_aux (hD : 1 ≤ D) (hF : IsMergeInput u F) :
    IsBallMerge D W F (mergeOutput D W F) := by
  let s := {j : ℕ | 1 ≤ j ∧ IsIsolated D (mergeRoundsFn D W F j)}
  have hm : max 1 W ∈ s := ⟨le_max_left _ _, mergeRoundsFn_isolated_of_pos_weight (fun B hB => (hF.1 B hB).2.2.1)⟩
  have hi : sInf s ∈ s := Nat.sInf_mem ⟨_, hm⟩
  exact ⟨sInf s, hi.1, mergeRounds_mergeRoundsFn hD hF _, hi.2⟩

/-- The merge as a function (`MergeFun`) is the merge relation `IsBallMerge` (Section 13): the
function `mergeOutput` is the unique `G` with `IsBallMerge D W F G`. -/
theorem mergeOutput_isBallMerge (D : ℝ) (hD : 1 ≤ D) (W : ℕ) (u : ℝ) (F : Set (MBall d ι))
    (hF : IsMergeInput u F) : IsBallMerge D W F (mergeOutput D W F) := by
  exact mergeOutput_isBallMerge_aux hD hF

/-- **Merges (a), rounds** (Section 13): at most `W` rounds occur (one round if `W = 0`). -/
theorem ballMerge_rounds (D : ℝ) (hD : 1 ≤ D) (W : ℕ) (u : ℝ) (F G : Set (MBall d ι))
    (hF : IsMergeInput u F) (h : IsBallMerge D W F G) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ max 1 W ∧ MergeRounds D W k F G := by
  rw [ballMerge_eq_mergeRoundsFn hD hF h]
  exact ⟨max 1 W, le_max_left _ _, le_rfl, mergeRounds_mergeRoundsFn hD hF _⟩

/-- **Merges (a), retained balls** (Section 13): weight between `1` and `W`, radius at most
`(4D+4)^{w-1} u`; the output is again locally finite. -/
theorem ballMerge_retained (D : ℝ) (hD : 1 ≤ D) (W : ℕ) (u : ℝ) (F G : Set (MBall d ι))
    (hF : IsMergeInput u F) (h : IsBallMerge D W F G) :
    (∀ M ∈ G, 1 ≤ M.weight ∧ M.weight ≤ W ∧ M.radius ≤ (4 * D + 4) ^ (M.weight - 1) * u) ∧
      IsMergeInput ((4 * D + 4) ^ (W - 1) * u) G := by
  rw [ballMerge_eq_mergeRoundsFn hD hF h]
  have hj : max 1 W = (max 1 W - 1) + 1 := by omega
  rw [hj]
  exact ⟨mergeRoundsFn_retained hD hF _, (mergeRoundsFn_input hD hF _).1⟩

end IsotropicDrift.Construction
