/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# Local finiteness of families with bounded radii

A family of closed balls of uniformly bounded nonnegative radii is locally finite exactly when
its centers have finite preimages of bounded sets. This also controls the concentric enlargements
used in Definition `d.admission` (Section 13).
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {ι κ : Type*}

/-- A meeting ball has its center within the radius bound of the set it meets. -/
theorem MBall.norm_center_le_of_meets (B : MBall d ι) {E : Set (PDE.Vec d)} {M u : ℝ}
    (hM : ∀ x ∈ E, ‖x‖ ≤ M) (hu : B.radius ≤ u) (hE : (B.carrier ∩ E).Nonempty) :
    ‖B.center‖ ≤ M + u := by
  obtain ⟨x, hx, hxE⟩ := hE
  have hdist : ‖B.center - x‖ ≤ B.radius := by
    rw [norm_sub_rev]
    exact (PDE.norm_le_vecEuclideanNorm (x - B.center)).trans hx
  calc
    ‖B.center‖ ≤ ‖B.center - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (B.center - x) x
    _ ≤ M + u := by linarith only [hM x hxE, hdist, hu]

/-- A radius bound turns local finiteness of centers into local finiteness of carriers. -/
theorem finite_meeting_of_finite_centers {F : Set (MBall d ι)} {u : ℝ}
    (hu : ∀ B ∈ F, B.radius ≤ u)
    (hf : ∀ M : ℝ, {B ∈ F | ‖B.center‖ ≤ M}.Finite)
    (E : Set (PDE.Vec d)) (hE : Bornology.IsBounded E) :
    {B ∈ F | (B.carrier ∩ E).Nonempty}.Finite := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hE
  exact (hf (M + u)).subset fun B ⟨hB, hm⟩ =>
    ⟨hB, B.norm_center_le_of_meets hM (hu B hB) hm⟩

/-- The centers of a merge input have finite preimages of bounded sets. -/
theorem IsMergeInput.finite_centers {F : Set (MBall d ι)} {u : ℝ}
    (hF : IsMergeInput u F) (M : ℝ) : {B ∈ F | ‖B.center‖ ≤ M}.Finite := by
  apply (hF.2.2 (Metric.closedBall 0 M) Metric.isBounded_closedBall).subset
  intro B ⟨hB, hM⟩
  exact ⟨hB, B.center, B.center_mem_carrier (hF.1 B hB).1,
    Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hM)⟩

/-- A family obtained by a center-preserving map from a locally finite family of centers
is locally finite at its centers. -/
theorem finite_centers_image {F : Set (MBall d ι)} {G : Set (MBall d κ)}
    (f : MBall d ι → MBall d κ) (hcenter : ∀ B, (f B).center = B.center)
    (hf : ∀ M : ℝ, {B ∈ F | ‖B.center‖ ≤ M}.Finite) (hG : G ⊆ f '' F) (M : ℝ) :
    {B ∈ G | ‖B.center‖ ≤ M}.Finite := by
  apply ((hf M).image f).subset
  intro B ⟨hB, hM⟩
  obtain ⟨A, hA, rfl⟩ := hG hB
  exact ⟨A, ⟨hA, hcenter A ▸ hM⟩, rfl⟩

/-- Restrict a merge input and increase its radius bound. -/
theorem IsMergeInput.mono {F G : Set (MBall d ι)} {u v : ℝ}
    (hF : IsMergeInput u F) (hG : G ⊆ F) (hu : u ≤ v) : IsMergeInput v G := by
  refine ⟨?_, fun _ hB _ hB' hne => hF.2.1 (hG hB) (hG hB') hne, fun E hE => (hF.2.2 E hE).subset ?_⟩
  · intro B hB
    obtain ⟨h₁, h₂, hw, ha⟩ := hF.1 B (hG hB)
    exact ⟨h₁, h₂.trans hu, hw, ha⟩
  · exact fun B ⟨hB, hm⟩ => ⟨hG hB, hm⟩

/-- Distinct inputs indexed by distinct singleton ancestries have disjoint ancestries. -/
theorem pairwiseDisjoint_ancestry_singleton_image {A : Set ι} (f : ι → MBall d ι)
    (hf : ∀ a ∈ A, (f a).ancestry = {a}) : (f '' A).PairwiseDisjoint MBall.ancestry := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
  change Disjoint (f a).ancestry (f b).ancestry
  rw [hf a ha, hf b hb, Set.disjoint_singleton_right, Set.mem_singleton_iff]
  exact fun heq => hne (congrArg f heq.symm)

end IsotropicDrift.Construction
