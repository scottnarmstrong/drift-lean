/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.MergeFun
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Merges commute with Euclidean motions (Section 13)

A homeomorphism of `ℝ^d` preserving the Euclidean distance moves the centers of the weighted
balls, and an equivalence relabels their ancestries. The minimal enclosing balls, the joining
graph, the cap and hence every round of the merge are transported by this map.
-/

@[expose] public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {ι κ : Type*}

/-- The weighted ball moved by `e`, with its ancestry relabelled by `f`. -/
def motionBall (e : PDE.Vec d ≃ₜ PDE.Vec d) (f : ι ≃ κ) : MBall d ι ≃ MBall d κ where
  toFun B := ⟨e B.center, B.radius, B.weight, f '' B.ancestry⟩
  invFun B := ⟨e.symm B.center, B.radius, B.weight, f.symm '' B.ancestry⟩
  left_inv B := by
    cases B
    simp only [e.symm_apply_apply, f.symm_image_image]
  right_inv B := by
    cases B
    simp only [e.apply_symm_apply, f.image_symm_image]

variable {e : PDE.Vec d ≃ₜ PDE.Vec d}
  (he : ∀ x y, PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y))

include he

theorem motion_image_eBall (x : PDE.Vec d) (r : ℝ) : e '' eBall x r = eBall (e x) r := by
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  change PDE.vecEuclideanNorm (y - x) < r ↔ PDE.vecEuclideanNorm (e y - e x) < r
  rw [he]

theorem motion_image_closedEBall (x : PDE.Vec d) (r : ℝ) :
    e '' closedEBall x r = closedEBall (e x) r := by
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  change PDE.vecEuclideanNorm (y - x) ≤ r ↔ PDE.vecEuclideanNorm (e y - e x) ≤ r
  rw [he]

theorem motion_minEnclosingBall (E : Set (PDE.Vec d)) (c : PDE.Vec d) (r : ℝ) :
    IsMinEnclosingBall (e '' E) (e c, r) ↔ IsMinEnclosingBall E (c, r) := by
  have key (c : PDE.Vec d) (r : ℝ) :
      e '' E ⊆ closedEBall (e c) r ↔ E ⊆ closedEBall c r := by
    rw [← motion_image_closedEBall he, image_subset_image_iff e.injective]
  refine and_congr (key c r) ⟨fun h c' r' hc => h (e c') r' ((key c' r').mpr hc),
    fun h c' r' hc => ?_⟩
  obtain ⟨c', rfl⟩ := e.surjective c'
  exact h c' r' ((key c' r').mp hc)

variable (f : ι ≃ κ)

theorem motionBall_isJoined (D : ℝ) (A B : MBall d ι) :
    IsJoined D (motionBall e f A) (motionBall e f B) ↔ IsJoined D A B := by
  change PDE.vecEuclideanNorm (e A.center - e B.center) ≤ _ ↔ _
  rw [he]
  rfl

theorem motionBall_joinComponent (D : ℝ) (F : Set (MBall d ι)) (B : MBall d ι) :
    joinComponent D (motionBall e f '' F) (motionBall e f B) =
      motionBall e f '' joinComponent D F B := by
  set m := motionBall e f
  ext C
  obtain ⟨C, rfl⟩ := m.surjective C
  rw [m.injective.mem_set_image]
  constructor
  · intro h
    have h' := Relation.ReflTransGen.lift (p := fun a b => b ∈ F ∧ IsJoined D a b) m.symm
      (fun a b (hab : b ∈ m '' F ∧ IsJoined D a b) => by
        obtain ⟨b, rfl⟩ := m.surjective b
        obtain ⟨a, rfl⟩ := m.surjective a
        change m.symm (m b) ∈ F ∧ IsJoined D (m.symm (m a)) (m.symm (m b))
        rw [m.symm_apply_apply, m.symm_apply_apply]
        exact ⟨m.injective.mem_set_image.mp hab.1, (motionBall_isJoined he f D a b).mp hab.2⟩)
      _ _ h
    change Relation.ReflTransGen _ (m.symm (m B)) (m.symm (m C)) at h'
    rwa [m.symm_apply_apply, m.symm_apply_apply] at h'
  · intro h
    exact Relation.ReflTransGen.lift (p := fun a b => b ∈ m '' F ∧ IsJoined D a b) m
      (fun a b (hab : b ∈ F ∧ IsJoined D a b) =>
        ⟨mem_image_of_mem m hab.1, (motionBall_isJoined he f D a b).mpr hab.2⟩) _ _ h

omit he in
theorem motionBall_isOverCap (W : ℕ) (C : Set (MBall d ι)) :
    IsOverCap W (motionBall e f '' C) ↔ IsOverCap W C := by
  set m := motionBall e f
  constructor
  · rintro ⟨s, hs, hw⟩
    refine ⟨s.map m.symm.toEmbedding, ?_, ?_⟩
    · intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      obtain ⟨A', hA', rfl⟩ := hs hA
      change m.symm (m A') ∈ C
      rwa [m.symm_apply_apply]
    · rw [Finset.sum_map]
      exact hw
  · rintro ⟨s, hs, hw⟩
    refine ⟨s.map m.toEmbedding, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact image_mono hs
    · rw [Finset.sum_map]
      exact hw

omit he in
private theorem motionBall_weightSums (C : Set (MBall d ι)) :
    {k : ℕ | ∃ s : Finset (MBall d κ), (↑s : Set (MBall d κ)) ⊆ motionBall e f '' C ∧
      k = ∑ B ∈ s, B.weight} =
    {k : ℕ | ∃ s : Finset (MBall d ι), (↑s : Set (MBall d ι)) ⊆ C ∧ k = ∑ B ∈ s, B.weight} := by
  set m := motionBall e f
  ext k
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.map m.symm.toEmbedding, ?_, ?_⟩
    · intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      obtain ⟨A', hA', rfl⟩ := hs hA
      change m.symm (m A') ∈ C
      rwa [m.symm_apply_apply]
    · rw [Finset.sum_map]
      rfl
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.map m.toEmbedding, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact image_mono hs
    · rw [Finset.sum_map]
      rfl

theorem motionBall_isMergedBall (C : Set (MBall d ι)) (M : MBall d ι) :
    IsMergedBall (motionBall e f '' C) (motionBall e f M) ↔ IsMergedBall C M := by
  have hU : (⋃ B ∈ motionBall e f '' C, B.carrier) = e '' ⋃ B ∈ C, B.carrier := by
    rw [biUnion_image, image_iUnion₂]
    exact iUnion₂_congr fun B _ => (motion_image_closedEBall he B.center B.radius).symm
  have hA : (⋃ B ∈ motionBall e f '' C, B.ancestry) = f '' ⋃ B ∈ C, B.ancestry := by
    rw [biUnion_image, image_iUnion₂]
    rfl
  unfold IsMergedBall
  rw [hU, hA, motionBall_weightSums]
  exact and_congr (motion_minEnclosingBall he _ _ _)
    (and_congr Iff.rfl f.injective.image_injective.eq_iff)

theorem motionBall_mergeRoundSet (D : ℝ) (W : ℕ) (F : Set (MBall d ι)) :
    mergeRoundSet D W (motionBall e f '' F) = motionBall e f '' mergeRoundSet D W F := by
  have hcond (B M : MBall d ι) :
      (¬ IsOverCap W (joinComponent D (motionBall e f '' F) (motionBall e f B)) ∧
        ((joinComponent D (motionBall e f '' F) (motionBall e f B) = {motionBall e f B} ∧
            motionBall e f M = motionBall e f B) ∨
          ((joinComponent D (motionBall e f '' F) (motionBall e f B)).Nontrivial ∧
            IsMergedBall (joinComponent D (motionBall e f '' F) (motionBall e f B))
              (motionBall e f M)))) ↔
      (¬ IsOverCap W (joinComponent D F B) ∧
        ((joinComponent D F B = {B} ∧ M = B) ∨
          ((joinComponent D F B).Nontrivial ∧ IsMergedBall (joinComponent D F B) M))) := by
    have hn : (motionBall e f '' joinComponent D F B).Nontrivial ↔
        (joinComponent D F B).Nontrivial := by
      constructor
      · intro h
        have h' := h.image (motionBall e f).symm.injective
        rwa [(motionBall e f).symm_image_image] at h'
      · exact fun h => h.image (motionBall e f).injective
    rw [motionBall_joinComponent he, motionBall_isOverCap, hn, motionBall_isMergedBall he,
      ← image_singleton, (motionBall e f).injective.image_injective.eq_iff,
      (motionBall e f).injective.eq_iff]
  ext M
  obtain ⟨M, rfl⟩ := (motionBall e f).surjective M
  rw [(motionBall e f).injective.mem_set_image]
  constructor
  · rintro ⟨B, ⟨A, hA, rfl⟩, h⟩
    exact ⟨A, hA, (hcond A M).mp h⟩
  · rintro ⟨B, hB, h⟩
    exact ⟨_, mem_image_of_mem _ hB, (hcond B M).mpr h⟩

theorem motionBall_mergeRoundsFn (D : ℝ) (W : ℕ) (F : Set (MBall d ι)) (j : ℕ) :
    mergeRoundsFn D W (motionBall e f '' F) j = motionBall e f '' mergeRoundsFn D W F j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change mergeRoundSet D W (mergeRoundsFn D W (motionBall e f '' F) j) = _
    rw [ih, motionBall_mergeRoundSet he]
    rfl

theorem motionBall_isIsolated (D : ℝ) (F : Set (MBall d ι)) :
    IsIsolated D (motionBall e f '' F) ↔ IsIsolated D F := by
  constructor
  · intro h A hA B hB hne hj
    exact h (mem_image_of_mem _ hA) (mem_image_of_mem _ hB)
      ((motionBall e f).injective.ne hne) ((motionBall_isJoined he f D A B).mpr hj)
  · rintro h _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne hj
    exact h hA hB (fun hab => hne (congrArg _ hab)) ((motionBall_isJoined he f D A B).mp hj)

/-- **The merge commutes with motions** (Section 13). -/
theorem motionBall_mergeOutput (D : ℝ) (W : ℕ) (F : Set (MBall d ι)) :
    mergeOutput D W (motionBall e f '' F) = motionBall e f '' mergeOutput D W F := by
  unfold mergeOutput
  have hs : {j : ℕ | 1 ≤ j ∧ IsIsolated D (mergeRoundsFn D W (motionBall e f '' F) j)} =
      {j : ℕ | 1 ≤ j ∧ IsIsolated D (mergeRoundsFn D W F j)} := by
    ext j
    exact and_congr Iff.rfl (by rw [motionBall_mergeRoundsFn he, motionBall_isIsolated he])
  rw [hs, motionBall_mergeRoundsFn he]

end IsotropicDrift.Construction

end
