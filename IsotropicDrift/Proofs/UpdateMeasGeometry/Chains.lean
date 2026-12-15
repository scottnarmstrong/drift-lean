/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.Connected.Basic

/-!
# Components of a union of open connected sets: the chain formula

For a family of open preconnected sets `B i`, `i ∈ S`, the connected component of `y` in
`⋃ i ∈ S, B i` is the union of the sets reached from `y` by a finite chain of consecutively
intersecting members.  The reached indices are built step by step, so that their membership events
are measurable when the incidences of the members are (random components in `d.update`,
Section 11).
-/

public section

open Set

namespace IsotropicDrift.Proofs.UpdateMeasGeometry

variable {X : Type*} {ι : Type*}

/-- The indices reached from `y` by a chain of at most `n + 1` consecutively intersecting members
of the family. -/
@[expose] def chainReach (B : ι → Set X) (S : Set ι) (y : X) : ℕ → Set ι
  | 0 => {j | j ∈ S ∧ y ∈ B j}
  | n + 1 => chainReach B S y n ∪ {j | j ∈ S ∧ ∃ k ∈ chainReach B S y n, (B k ∩ B j).Nonempty}

theorem chainReach_subset (B : ι → Set X) (S : Set ι) (y : X) :
    ∀ n, chainReach B S y n ⊆ S
  | 0 => fun _ h => h.1
  | n + 1 => fun _ h => h.elim (fun h => chainReach_subset B S y n h) fun h => h.1

/-- **The chain formula for the connected component.** -/
theorem connectedComponentIn_biUnion_eq [TopologicalSpace X] {B : ι → Set X} {S : Set ι}
    (hopen : ∀ i ∈ S, IsOpen (B i)) (hconn : ∀ i ∈ S, IsPreconnected (B i)) (y : X) :
    connectedComponentIn (⋃ i ∈ S, B i) y =
      ⋃ j ∈ ⋃ n, chainReach B S y n, B j := by
  set W : Set X := ⋃ i ∈ S, B i with hW
  have hsub : ∀ j ∈ S, B j ⊆ W := fun j hj => subset_biUnion_of_mem (u := B) hj
  refine Subset.antisymm ?_ ?_
  · intro x hx
    have hyW : y ∈ W := connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩
    let R : Set ι := ⋃ n, chainReach B S y n
    have hRS : R ⊆ S := iUnion_subset fun n => chainReach_subset B S y n
    let U : Set X := ⋃ j ∈ R, B j
    let V : Set X := ⋃ j ∈ S \ R, B j
    have hU : IsOpen U := isOpen_biUnion fun j hj => hopen j (hRS hj)
    have hV : IsOpen V := isOpen_biUnion fun j hj => hopen j hj.1
    have hUV : Disjoint U V := by
      refine Set.disjoint_left.2 fun z hzU hzV => ?_
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hzU
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hzV
      obtain ⟨n, hn⟩ := mem_iUnion.1 hk
      exact hj.2 (mem_iUnion.2 ⟨n + 1, Or.inr ⟨hj.1, k, hn, z, hzk, hzj⟩⟩)
    have hcover : connectedComponentIn W y ⊆ U ∪ V := by
      intro z hz
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 (connectedComponentIn_subset W y hz)
      by_cases h : j ∈ R
      · exact Or.inl (mem_biUnion h hzj)
      · exact Or.inr (mem_biUnion (show j ∈ S \ R from ⟨hj, h⟩) hzj)
    have hyU : y ∈ U := by
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyW
      exact mem_biUnion (mem_iUnion.2 ⟨0, show j ∈ chainReach B S y 0 from ⟨hj, hyj⟩⟩) hyj
    have h := isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV hcover
      ⟨y, mem_connectedComponentIn hyW, hyU⟩
    exact h hx
  · have key : ∀ n, ∀ j ∈ chainReach B S y n, B j ⊆ connectedComponentIn W y := by
      intro n
      induction n with
      | zero =>
        intro j hj
        exact (hconn j hj.1).subset_connectedComponentIn hj.2 (hsub j hj.1)
      | succ n ih =>
        rintro j (hj | ⟨hj, k, hk, z, hzk, hzj⟩)
        · exact ih j hj
        have hz := ih k hk hzk
        rw [connectedComponentIn_eq hz]
        exact (hconn j hj).subset_connectedComponentIn hzj (hsub j hj)
    refine iUnion₂_subset fun j hj => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 hj
    exact key n j hn

end IsotropicDrift.Proofs.UpdateMeasGeometry

end
