/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Merge.Retained

/-!
# Isolation of the iterated merge

Each edge after round `j` has an endpoint of weight at least `j + 1`.
This argument uses positivity of input weights and the cap on each retained component.
-/

public section

namespace IsotropicDrift.Construction

open Set

variable {d : ℕ} {ι : Type*} {D : ℝ} {W : ℕ} {F : Set (MBall d ι)}

theorem joinComponent_eq_singleton_of_no_edges {B : MBall d ι}
    (h : (joinComponent D F B).Pairwise fun A C => ¬ IsJoined D A C) :
    joinComponent D F B = {B} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_joinComponent_self, ?_⟩
  intro C hC
  change Relation.ReflTransGen (fun a b => b ∈ F ∧ IsJoined D a b) B C at hC
  induction hC with
  | refl => rfl
  | tail hAC edge ih =>
    have he : _ = _ := Classical.byContradiction fun hn =>
      h hAC (Relation.ReflTransGen.tail hAC edge) hn edge.2
    exact he.symm.trans ih

private theorem mergeRound_new_weight {j : ℕ}
    (hF : ∀ B ∈ F, 1 ≤ B.weight)
    (hedge : ∀ A ∈ F, ∀ C ∈ F, A ≠ C → IsJoined D A C →
      j + 1 ≤ A.weight ∨ j + 1 ≤ C.weight)
    {B M : MBall d ι} (hB : B ∈ F) (hc : ¬ IsOverCap W (joinComponent D F B))
    (hn : (joinComponent D F B).Nontrivial) (hm : IsMergedBall (joinComponent D F B) M) :
    j + 2 ≤ M.weight := by
  have hpos := fun A hA => hF A (joinComponent_subset (D := D) hB hA)
  have hfin := finite_of_encard_le_coe (encard_le_of_not_overCap hpos hc)
  have hcard := one_lt_ncard_iff_nontrivial_and_finite.mpr ⟨hn, hfin⟩
  have hw := hm.2.1.unique (finite_weight_isLUB hfin)
  obtain ⟨A, hA, C, hC, hne, hj⟩ : ∃ A ∈ joinComponent D F B, ∃ C ∈ joinComponent D F B,
      A ≠ C ∧ IsJoined D A C := by
    by_contra! h
    exact not_nontrivial_singleton ((joinComponent_eq_singleton_of_no_edges h) ▸ hn)
  have hw' (T : MBall d ι) (hT : T ∈ joinComponent D F B) :
      T.weight + ((joinComponent D F B).ncard - 1) ≤ M.weight := by
    rw [hw]
    exact weight_add_ncard_sub_one_le_sum hfin hpos hT
  have hA' := hw' A hA
  have hC' := hw' C hC
  rcases hedge A (joinComponent_subset (D := D) hB hA) C (joinComponent_subset hB hC) hne hj with h | h <;>
    omega

private theorem mergeRound_weight_bounds (hF : ∀ B ∈ F, 1 ≤ B.weight)
    {M : MBall d ι} (hM : M ∈ mergeRoundSet D W F) : 1 ≤ M.weight ∧ M.weight ≤ W := by
  obtain ⟨B, hB, hc, hB'⟩ := hM
  have hp := fun A hA => hF A (joinComponent_subset (D := D) hB hA)
  have hfin := finite_of_encard_le_coe (encard_le_of_not_overCap hp hc)
  have hw := (mergeRound_seed_data hfin hB').2.1
  have hlo := weight_add_ncard_sub_one_le_sum hfin hp (A := B) mem_joinComponent_self
  have hhi := weightSum_le_cap hfin hc
  have hBpos := hF B hB
  omega

private theorem mergeRoundsFn_weight_pos (hF : ∀ B ∈ F, 1 ≤ B.weight) (j : ℕ) :
    ∀ B ∈ mergeRoundsFn D W F j, 1 ≤ B.weight := by
  induction j with
  | zero => exact hF
  | succ j ih => exact fun B hB => (mergeRound_weight_bounds ih (M := B) (W := W) hB).1

private theorem mergeRoundsFn_edge_weight (hF : ∀ B ∈ F, 1 ≤ B.weight) (j : ℕ) :
    ∀ A ∈ mergeRoundsFn D W F j, ∀ C ∈ mergeRoundsFn D W F j, A ≠ C → IsJoined D A C →
      j + 1 ≤ A.weight ∨ j + 1 ≤ C.weight := by
  induction j with
  | zero => exact fun _ hA _ _ _ _ => Or.inl (hF _ hA)
  | succ j ih =>
    intro M hM N hN hne hj
    have hp := mergeRoundsFn_weight_pos (D := D) (W := W) hF j
    obtain ⟨B, hB, hc, hB' | ⟨hn, hm⟩⟩ := hM
    · obtain ⟨C, hC, hc', hC' | ⟨hn', hm'⟩⟩ := hN
      · obtain ⟨he, rfl⟩ := hB'
        obtain ⟨_, rfl⟩ := hC'
        exact (hne (mem_singleton_iff.mp (he ▸
          component_mem_of_joined (B := M) mem_joinComponent_self hC hj)).symm).elim
      · exact Or.inr (mergeRound_new_weight hp ih hC hc' hn' hm')
    · exact Or.inl (mergeRound_new_weight hp ih hB hc hn hm)

theorem mergeRoundsFn_isolated_of_pos_weight (hF : ∀ B ∈ F, 1 ≤ B.weight) :
    IsIsolated D (mergeRoundsFn D W F (max 1 W)) := by
  obtain ⟨j, hj⟩ : ∃ j, max 1 W = j + 1 := ⟨max 1 W - 1, by omega⟩
  intro A hA B hB hne hj'
  have hp := mergeRoundsFn_weight_pos (D := D) (W := W) hF j
  have hAl := (mergeRound_weight_bounds hp (W := W) (M := A) (hj ▸ hA)).2
  have hBl := (mergeRound_weight_bounds hp (W := W) (M := B) (hj ▸ hB)).2
  rcases mergeRoundsFn_edge_weight hF (max 1 W) A hA B hB hne hj' with h | h <;> omega

theorem mergeOutput_isolated_of_pos_weight (hF : ∀ B ∈ F, 1 ≤ B.weight) :
    IsIsolated D (mergeOutput D W F) := by
  let s := {j : ℕ | 1 ≤ j ∧ IsIsolated D (mergeRoundsFn D W F j)}
  have hm : max 1 W ∈ s := ⟨le_max_left _ _, mergeRoundsFn_isolated_of_pos_weight hF⟩
  have hi : sInf s ∈ s := Nat.sInf_mem ⟨_, hm⟩
  exact hi.2

end IsotropicDrift.Construction
