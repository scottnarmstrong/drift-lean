/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Configurations
public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Construction.MergeFun

/-!
# Rigid motions of the repair (`p.records`(v), Section 13)

A motion is a homeomorphism of `ℝ^d` that preserves Euclidean distances, open cubes and Lebesgue
measure; translations by lattice points and signed permutations are motions. The records, pending
entries and holes are moved along. These lemmas are the vocabulary of the covariance of every step
of the repair.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A rigid motion of the construction: it moves points, and preserves the Euclidean distance,
the open cubes and Lebesgue measure. -/
structure Motion (d : ℕ) where
  e : PDE.Vec d ≃ₜ PDE.Vec d
  dist_eq : ∀ x y, PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y)
  cube_image : ∀ x r, e '' cube x r = cube (e x) r
  measurePreserving : MeasurePreserving e volume volume

namespace Motion

variable (M : Motion d)

theorem norm_sub_eq (x y : PDE.Vec d) :
    PDE.vecEuclideanNorm (M.e x - M.e y) = PDE.vecEuclideanNorm (x - y) := M.dist_eq x y

theorem mem_eBall_iff (x y : PDE.Vec d) (r : ℝ) : M.e x ∈ eBall (M.e y) r ↔ x ∈ eBall y r := by
  change PDE.vecEuclideanNorm (M.e x - M.e y) < r ↔ PDE.vecEuclideanNorm (x - y) < r
  rw [M.dist_eq]

theorem mem_closedEBall_iff (x y : PDE.Vec d) (r : ℝ) :
    M.e x ∈ closedEBall (M.e y) r ↔ x ∈ closedEBall y r := by
  change PDE.vecEuclideanNorm (M.e x - M.e y) ≤ r ↔ PDE.vecEuclideanNorm (x - y) ≤ r
  rw [M.dist_eq]

theorem image_eBall (y : PDE.Vec d) (r : ℝ) : M.e '' eBall y r = eBall (M.e y) r := by
  ext x
  obtain ⟨x, rfl⟩ := M.e.surjective x
  rw [M.e.injective.mem_set_image, M.mem_eBall_iff]

theorem image_closedEBall (y : PDE.Vec d) (r : ℝ) :
    M.e '' closedEBall y r = closedEBall (M.e y) r := by
  ext x
  obtain ⟨x, rfl⟩ := M.e.surjective x
  rw [M.e.injective.mem_set_image, M.mem_closedEBall_iff]

theorem mem_cube_iff (x y : PDE.Vec d) (r : ℝ) : M.e x ∈ cube (M.e y) r ↔ x ∈ cube y r := by
  rw [← M.cube_image, M.e.injective.mem_set_image]

theorem norm_sub_symm_eq (x y : PDE.Vec d) :
    PDE.vecEuclideanNorm (M.e.symm x - M.e.symm y) = PDE.vecEuclideanNorm (x - y) := by
  rw [← M.dist_eq, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- The record with its failure sites moved. -/
noncomputable def moveRecord (q : Record d) : Record d := ⟨q.date, q.sites.image M.e⟩

/-- The hole with its carrier and root moved. -/
def moveHole (D : Hole d) : Hole d := ⟨M.e '' D.carrier, M.e D.rootCenter, D.rootRadius⟩

/-- The pending entry with the base and the owner moved (the entry `mapCenters`). -/
noncomputable def movePending (q : PendingEntry d) : PendingEntry d :=
  ⟨q.kind, M.moveRecord q.owner, M.e q.baseCenter, q.baseRadius⟩

theorem movePending_eq_mapCenters (q : PendingEntry d) :
    M.movePending q = q.mapCenters M.e := by
  simp [movePending, moveRecord, PendingEntry.mapCenters]

theorem moveRecord_injective : Function.Injective M.moveRecord := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  simp only [moveRecord, Record.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have : s = t := by
    ext x
    have := congrArg (fun u : Finset (PDE.Vec d) => M.e x ∈ u) h
    simpa [Finset.mem_image, M.e.injective.eq_iff] using this
  rw [this]

theorem movePending_injective : Function.Injective M.movePending := by
  rintro ⟨k, q, c, r⟩ ⟨k', q', c', r'⟩ h
  simp only [movePending, PendingEntry.mk.injEq] at h
  obtain ⟨rfl, h1, h2, rfl⟩ := h
  rw [M.moveRecord_injective h1, M.e.injective h2]

theorem moveHole_injective : Function.Injective M.moveHole := by
  rintro ⟨U, c, r⟩ ⟨U', c', r'⟩ h
  simp only [moveHole, Hole.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  rw [M.e.injective.image_injective h1, M.e.injective h2]

/-- The region of the moved set in the moved holes is the moved region. -/
theorem image_region (D : Set (Hole d)) (B : Set (PDE.Vec d)) :
    M.e '' region D B = region (M.moveHole '' D) (M.e '' B) := by
  ext y
  obtain ⟨y, rfl⟩ := M.e.surjective y
  rw [M.e.injective.mem_set_image]
  simp only [region, mem_union, mem_iUnion, exists_prop, exists_mem_image]
  rw [M.e.injective.mem_set_image]
  refine or_congr Iff.rfl (exists_congr fun h => and_congr_right fun _ => ?_)
  have hne : (eBall (M.moveHole h).rootCenter (1.85 * (M.moveHole h).rootRadius) ∩ M.e '' B).Nonempty ↔
      (eBall h.rootCenter (1.85 * h.rootRadius) ∩ B).Nonempty := by
    change (eBall (M.e h.rootCenter) (1.85 * h.rootRadius) ∩ M.e '' B).Nonempty ↔ _
    rw [← M.image_eBall, ← image_inter M.e.injective]
    exact (image_nonempty)
  have hy : M.e y ∈ (M.moveHole h).carrier ↔ y ∈ h.carrier := by
    change M.e y ∈ M.e '' h.carrier ↔ _
    exact M.e.injective.mem_set_image
  rw [hne, hy]

/-- The pending material moves with the holes and the pending entries. -/
theorem image_pendingMaterial (D : Set (Hole d)) (P : Set (PendingEntry d)) :
    M.e '' pendingMaterial D P = pendingMaterial (M.moveHole '' D) (M.movePending '' P) := by
  unfold pendingMaterial
  rw [image_iUnion₂, biUnion_image]
  refine iUnion₂_congr fun q hq => ?_
  rw [M.image_region, M.image_eBall]
  rfl

theorem moveRecord_date (q : Record d) : (M.moveRecord q).date = q.date := rfl

theorem coe_moveRecord_sites (q : Record d) :
    ((M.moveRecord q).sites : Set (PDE.Vec d)) = M.e '' (q.sites : Set (PDE.Vec d)) := by
  simp [moveRecord, Finset.coe_image]

theorem isMinEnclosingBall_image (E : Set (PDE.Vec d)) (y : PDE.Vec d) (r : ℝ) :
    IsMinEnclosingBall (M.e '' E) (M.e y, r) ↔ IsMinEnclosingBall E (y, r) := by
  unfold IsMinEnclosingBall
  rw [← M.image_closedEBall, image_subset_image_iff M.e.injective]
  refine and_congr Iff.rfl ?_
  constructor
  · intro H c' r' hc
    refine H (M.e c') r' ?_
    rw [← M.image_closedEBall]
    exact image_mono hc
  · intro H c' r' hc
    obtain ⟨c', rfl⟩ := M.e.surjective c'
    rw [← M.image_closedEBall, image_subset_image_iff M.e.injective] at hc
    exact H c' r' hc

theorem moveRecord_surjective : Function.Surjective M.moveRecord := by
  rintro ⟨a, T⟩
  refine ⟨⟨a, T.image M.e.symm⟩, ?_⟩
  simp only [moveRecord, Record.mk.injEq, true_and]
  rw [Finset.image_image]
  simp

end Motion

end IsotropicDrift.Construction

end
