/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Merge
public import IsotropicDrift.Construction.MergeFun
import IsotropicDrift.Proofs.Merge.Discarded
import IsotropicDrift.Proofs.Merge.Isolation
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# `p.records`, step 3: the merge-level form of "no rejection" (Section 13)

An input ball of a merge is retained, inside a retained ball containing its ancestry, unless the
inputs within `W²(4D+4)^W u` of it have total weight above the cap (`ballMerge_discarded`). The
statement used below: if all the inputs near a ball `B` satisfy a predicate `P` and the weight of
any finite family of inputs satisfying `P` is at most `W`, then `B` is retained. Two inputs
with meeting carriers lie in the same retained ball.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ} {ι : Type*}

/-- An input ball all of whose neighbours within the discard distance satisfy `P`, where the
weight of any finite family of such inputs is at most `W`, is retained (Section 13). -/
theorem recordsSeal_retained_of_count {D : ℝ} (hD : 1 ≤ D) {W : ℕ} {u : ℝ}
    {F : Set (MBall d ι)} (hF : IsMergeInput u F) {B : MBall d ι} (hB : B ∈ F)
    (P : MBall d ι → Prop)
    (hP : ∀ B' ∈ F, (∃ x ∈ B'.carrier, ∃ z ∈ B.carrier,
      vecEuclideanNorm (x - z) ≤ (W : ℝ) ^ 2 * (4 * D + 4) ^ W * u) → P B')
    (hcount : ∀ s : Finset (MBall d ι), (↑s : Set (MBall d ι)) ⊆ {B' ∈ F | P B'} →
      ∑ B' ∈ s, B'.weight ≤ W) :
    ∃ M ∈ mergeOutput D W F, B.carrier ⊆ M.carrier ∧ B.ancestry ⊆ M.ancestry := by
  rcases ballMerge_discarded D hD W u F _ hF (mergeOutput_isBallMerge D hD W u F hF) B hB with
    h | ⟨s, hs, hlt⟩
  · exact h
  · exfalso
    have hsub : (↑s : Set (MBall d ι)) ⊆ {B' ∈ F | P B'} := fun B' hB' => by
      obtain ⟨hF', hx⟩ := hs hB'
      exact ⟨hF', hP B' hF' hx⟩
    exact absurd (hcount s hsub) (not_le.mpr hlt)

/-- Two inputs with meeting carriers, each inside a retained ball, lie in the same retained
ball (the retained balls are isolated). -/
theorem recordsSeal_same_retained {D : ℝ} (hD : 1 ≤ D) {W : ℕ} {F : Set (MBall d ι)}
    (hw : ∀ B ∈ F, 1 ≤ B.weight) {B B' M M' : MBall d ι}
    (hM : M ∈ mergeOutput D W F) (hM' : M' ∈ mergeOutput D W F)
    (hB : B.carrier ⊆ M.carrier) (hB' : B'.carrier ⊆ M'.carrier)
    (hmeet : (B.carrier ∩ B'.carrier).Nonempty) : M = M' := by
  by_contra hne
  have hiso := mergeOutput_isolated_of_pos_weight (D := D) (W := W) hw hM hM' hne
  obtain ⟨x, hx, hx'⟩ := hmeet
  have h1 : vecEuclideanNorm (x - M.center) ≤ M.radius := hB hx
  have h2 : vecEuclideanNorm (x - M'.center) ≤ M'.radius := hB' hx'
  have hr : 0 ≤ M.radius := (vecEuclideanNorm_nonneg _).trans h1
  have hr' : 0 ≤ M'.radius := (vecEuclideanNorm_nonneg _).trans h2
  apply hiso
  unfold IsJoined
  have htri := norm_sub_triangle M.center x M'.center
  rw [vecEuclideanNorm_sub_comm M.center x] at htri
  nlinarith only [htri, h1, h2, hr, hr', hD]

end IsotropicDrift.Construction.RecordsSeal

end
