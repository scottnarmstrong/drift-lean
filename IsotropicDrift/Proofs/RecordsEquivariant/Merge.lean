/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.Motion

/-!
# Ball merges under a motion (`p.records`(v), step 2; Section 13)

The merge of a family of weighted balls at separation `D` and cap `W` commutes with a rigid motion:
the merge of the moved family is the moved merge. The motion acts on the centers and, through a
given injective map `φ`, on the ancestries.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {ι ι' : Type*}

namespace Motion

variable (M : Motion d)

/-- The weighted ball with its center moved by `M` and its ancestry mapped by `φ`. -/
def moveBall (φ : ι → ι') (B : MBall d ι) : MBall d ι' :=
  ⟨M.e B.center, B.radius, B.weight, φ '' B.ancestry⟩

variable {M} {φ : ι → ι'}

theorem moveBall_injective (hφ : Function.Injective φ) : Function.Injective (M.moveBall φ) := by
  rintro ⟨c, r, w, a⟩ ⟨c', r', w', a'⟩ h
  simp only [moveBall, MBall.mk.injEq] at h
  obtain ⟨h1, rfl, rfl, h4⟩ := h
  rw [M.e.injective h1, hφ.image_injective h4]

theorem carrier_move (B : MBall d ι) : (M.moveBall φ B).carrier = M.e '' B.carrier :=
  (M.image_closedEBall _ _).symm

theorem isJoined_move (D : ℝ) (a b : MBall d ι) :
    IsJoined D (M.moveBall φ a) (M.moveBall φ b) ↔ IsJoined D a b := by
  unfold IsJoined
  exact by simp only [moveBall]; rw [M.dist_eq]

theorem joinComponent_move (hφ : Function.Injective φ) (D : ℝ) (F : Set (MBall d ι))
    (B : MBall d ι) :
    joinComponent D (M.moveBall φ '' F) (M.moveBall φ B) =
      M.moveBall φ '' joinComponent D F B := by
  have hG := moveBall_injective (M := M) hφ
  ext x
  constructor
  · intro hx
    have key : ∀ y, Relation.ReflTransGen (fun a b => b ∈ M.moveBall φ '' F ∧ IsJoined D a b)
        (M.moveBall φ B) y → ∃ B', y = M.moveBall φ B' ∧ B' ∈ joinComponent D F B := by
      intro y hy
      induction hy with
      | refl => exact ⟨B, rfl, Relation.ReflTransGen.refl⟩
      | tail _ hbc ih =>
        obtain ⟨B', rfl, hB'⟩ := ih
        obtain ⟨⟨x0, hx0, rfl⟩, hj⟩ := hbc
        exact ⟨x0, rfl, hB'.tail ⟨hx0, (isJoined_move D _ _).1 hj⟩⟩
    obtain ⟨B', rfl, hB'⟩ := key x hx
    exact ⟨B', hB', rfl⟩
  · rintro ⟨B', hB', rfl⟩
    exact Relation.ReflTransGen.lift (p := fun a b =>
        b ∈ M.moveBall φ '' F ∧ IsJoined D a b) (M.moveBall φ)
      (fun a b (h : b ∈ F ∧ IsJoined D a b) =>
        ⟨mem_image_of_mem _ h.1, (isJoined_move D a b).2 h.2⟩) _ _ hB'

theorem weightSums_move (hφ : Function.Injective φ) (C : Set (MBall d ι)) :
    {m : ℕ | ∃ s : Finset (MBall d ι'), (↑s : Set (MBall d ι')) ⊆ M.moveBall φ '' C ∧
      m = ∑ B ∈ s, B.weight} =
    {m : ℕ | ∃ s : Finset (MBall d ι), (↑s : Set (MBall d ι)) ⊆ C ∧ m = ∑ B ∈ s, B.weight} := by
  classical
  have hG := moveBall_injective (M := M) hφ
  ext m
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨s', hs', rfl⟩ := Finset.subset_set_image_iff.1 hs
    exact ⟨s', hs', Finset.sum_image fun a _ b _ h => hG h⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.image (M.moveBall φ), by simpa using image_mono hs,
      (Finset.sum_image (f := fun B : MBall d ι' => B.weight) fun a _ b _ h => hG h).symm⟩

theorem isOverCap_move (hφ : Function.Injective φ) (W : ℕ) (C : Set (MBall d ι)) :
    IsOverCap W (M.moveBall φ '' C) ↔ IsOverCap W C := by
  unfold IsOverCap
  have := weightSums_move (M := M) hφ C
  constructor
  · rintro ⟨s, hs, hW⟩
    have hm : ∑ B ∈ s, B.weight ∈ {m : ℕ | ∃ s : Finset (MBall d ι'),
        (↑s : Set (MBall d ι')) ⊆ M.moveBall φ '' C ∧ m = ∑ B ∈ s, B.weight} := ⟨s, hs, rfl⟩
    rw [this] at hm
    obtain ⟨s', hs', h'⟩ := hm
    exact ⟨s', hs', h' ▸ hW⟩
  · rintro ⟨s, hs, hW⟩
    have hm : ∑ B ∈ s, B.weight ∈ {m : ℕ | ∃ s : Finset (MBall d ι),
        (↑s : Set (MBall d ι)) ⊆ C ∧ m = ∑ B ∈ s, B.weight} := ⟨s, hs, rfl⟩
    rw [← this] at hm
    obtain ⟨s', hs', h'⟩ := hm
    exact ⟨s', hs', h' ▸ hW⟩

theorem isMergedBall_move (hφ : Function.Injective φ) (C : Set (MBall d ι)) (B : MBall d ι) :
    IsMergedBall (M.moveBall φ '' C) (M.moveBall φ B) ↔ IsMergedBall C B := by
  unfold IsMergedBall
  rw [weightSums_move hφ]
  have hcar : (⋃ B' ∈ M.moveBall φ '' C, B'.carrier) = M.e '' ⋃ B' ∈ C, B'.carrier := by
    rw [image_iUnion₂, biUnion_image]
    exact iUnion₂_congr fun B' _ => carrier_move B'
  have hanc : (⋃ B' ∈ M.moveBall φ '' C, B'.ancestry) = φ '' ⋃ B' ∈ C, B'.ancestry := by
    rw [image_iUnion₂, biUnion_image]
    rfl
  rw [hcar, hanc]
  refine and_congr (M.isMinEnclosingBall_image _ _ _) (and_congr Iff.rfl ?_)
  exact (hφ.image_injective).eq_iff

theorem ancestry_iUnion_move (C : Set (MBall d ι)) :
    (⋃ B' ∈ M.moveBall φ '' C, B'.ancestry) = φ '' ⋃ B' ∈ C, B'.ancestry := by
  rw [image_iUnion₂, biUnion_image]
  rfl

theorem exists_preimage_of_isMergedBall (C : Set (MBall d ι))
    (B' : MBall d ι') (h : IsMergedBall (M.moveBall φ '' C) B') :
    ∃ B, M.moveBall φ B = B' := by
  refine ⟨⟨M.e.symm B'.center, B'.radius, B'.weight, ⋃ B ∈ C, B.ancestry⟩, ?_⟩
  have hanc := h.2.2
  rw [ancestry_iUnion_move] at hanc
  simp only [moveBall, Homeomorph.apply_symm_apply]
  rw [← hanc]

theorem mergeRoundSet_move (hφ : Function.Injective φ) (D : ℝ) (W : ℕ) (F : Set (MBall d ι)) :
    mergeRoundSet D W (M.moveBall φ '' F) = M.moveBall φ '' mergeRoundSet D W F := by
  have hG := moveBall_injective (M := M) hφ
  ext B'
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hcap, hcase⟩
    rw [joinComponent_move hφ, isOverCap_move hφ] at hcap
    rw [joinComponent_move hφ] at hcase
    rcases hcase with ⟨h1, rfl⟩ | ⟨h1, h2⟩
    · refine ⟨B, ⟨B, hB, hcap, Or.inl ⟨?_, rfl⟩⟩, rfl⟩
      rw [← image_singleton] at h1
      exact hG.image_injective h1
    · have h1' : (joinComponent D F B).Nontrivial := by
        by_contra hn
        rw [Set.not_nontrivial_iff] at hn
        exact (Set.not_nontrivial_iff.2 (hn.image _)) h1
      obtain ⟨B0, rfl⟩ := exists_preimage_of_isMergedBall _ _ h2
      exact ⟨B0, ⟨B, hB, hcap, Or.inr ⟨h1', (isMergedBall_move hφ _ _).1 h2⟩⟩, rfl⟩
  · rintro ⟨_, ⟨B, hB, hcap, hcase⟩, rfl⟩
    refine ⟨M.moveBall φ B, mem_image_of_mem _ hB, ?_, ?_⟩
    · rw [joinComponent_move hφ, isOverCap_move hφ]; exact hcap
    · rw [joinComponent_move hφ]
      rcases hcase with ⟨h1, rfl⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [h1, image_singleton], rfl⟩
      · exact Or.inr ⟨h1.image hG, (isMergedBall_move hφ _ _).2 h2⟩

theorem mergeRoundsFn_move (hφ : Function.Injective φ) (D : ℝ) (W : ℕ) (F : Set (MBall d ι))
    (j : ℕ) :
    mergeRoundsFn D W (M.moveBall φ '' F) j = M.moveBall φ '' mergeRoundsFn D W F j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [mergeRoundsFn, mergeRoundsFn, ih, mergeRoundSet_move hφ]

theorem isIsolated_move (hφ : Function.Injective φ) (D : ℝ) (F : Set (MBall d ι)) :
    IsIsolated D (M.moveBall φ '' F) ↔ IsIsolated D F := by
  have hG := moveBall_injective (M := M) hφ
  unfold IsIsolated
  constructor
  · intro h a ha b hb hab
    exact fun hj => h (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
      (fun e => hab (hG e)) ((isJoined_move D a b).2 hj)
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hj
    exact h ha hb (fun e => hab (e ▸ rfl)) ((isJoined_move D a b).1 hj)

/-- The merge commutes with a motion. -/
theorem mergeOutput_move (hφ : Function.Injective φ) (D : ℝ) (W : ℕ) (F : Set (MBall d ι)) :
    mergeOutput D W (M.moveBall φ '' F) = M.moveBall φ '' mergeOutput D W F := by
  unfold mergeOutput
  have : {j : ℕ | 1 ≤ j ∧ IsIsolated D (mergeRoundsFn D W (M.moveBall φ '' F) j)} =
      {j : ℕ | 1 ≤ j ∧ IsIsolated D (mergeRoundsFn D W F j)} := by
    ext j
    simp only [mem_ofPred_eq, mergeRoundsFn_move hφ, isIsolated_move hφ]
  rw [this, mergeRoundsFn_move hφ]

end Motion


end IsotropicDrift.Construction

end
