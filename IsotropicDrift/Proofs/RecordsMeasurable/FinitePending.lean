/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.Locality
import IsotropicDrift.Proofs.RecordsMeasurable.FiniteRecords
import IsotropicDrift.Proofs.Repair.InputGeometry
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Witness

/-!
# Finitely many pending entries meet a bounded set (Section 13)

A pending entry of `𝒫_{m+1}` is a continuing entry, determined by its owner (the least ball of a
raw cluster is unique), or an omission, determined by its owner and the candidate it omits. If every
pending entry meeting a bounded set has an owner whose raw cluster is near the set, then there are
finitely many owners (separation of raw clusters) and finitely many candidates (local finiteness of
the merge), hence finitely many entries.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A continuing entry is determined by its owner. -/
theorem continuing_owner_subsingleton (c : RepairCtx d) (hd : 0 < d) (hr : ∀ h, 0 < c.p.S.r h)
    (m : ℕ) {q : Record d} (hq : c.IsRecord q) :
    {e ∈ c.continuing m | e.owner = q}.Subsingleton := by
  rintro e ⟨⟨q₁, _, y₁, r₁, hy₁, rfl⟩, h₁⟩ e' ⟨⟨q₂, _, y₂, r₂, hy₂, rfl⟩, h₂⟩
  have h1 : q₁ = q := h₁
  have h2 : q₂ = q := h₂
  have hq₂ : c.IsRecord q₂ := h2 ▸ hq
  have h12 : q₁ = q₂ := h1.trans h2.symm
  subst h12
  obtain ⟨_, _, huniq⟩ := minEnclosingBall_existsUnique (c.cluster q₁)
    (UpdateRecords.IsRecord.cluster_nonempty hq₂ (UpdateRecords.bRad_pos c hd _ (hr _)))
    (UpdateRecords.cluster_isBounded c q₁)
  have h := (huniq _ hy₁).trans (huniq _ hy₂).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

private theorem recMeas_owner_active (c : RepairCtx d) (m : ℕ) {e : PendingEntry d}
    (he : e ∈ c.pendingNext m) : e.owner ∈ c.activeAfter m := by
  rcases he with ⟨q, hq, y, r, hy, rfl⟩ | ⟨_, α, hα, hqual, q, hv, rfl⟩
  · exact hq.1
  · exact hv.1

/-- If every pending entry of `𝒫_{m+1}` has an owner whose raw cluster is near the points of its
base, and the candidates form a locally finite merge, then only finitely many pending entries
have a base meeting a bounded set. -/
theorem pendingMeeting_finite_of_near (c : RepairCtx d) (hd : 0 < d) (hr : ∀ h, 0 < c.p.S.r h)
    (m : ℕ) {R u : ℝ}
    (hclu : ∀ e ∈ c.pendingNext m, ∀ x ∈ eBall e.baseCenter e.baseRadius,
      ∃ y ∈ c.cluster e.owner, PDE.vecEuclideanNorm (x - y) < R)
    (hcand : 9 ≤ m + 1 → IsMergeInput u (c.candidates (c.activeAfter m) m))
    {V : Set (PDE.Vec d)} (hV : Bornology.IsBounded V) :
    (pendingMeeting V (c.pendingNext m)).Finite := by
  classical
  obtain ⟨M, hM⟩ := hV.subset_closedBall (0 : PDE.Vec d)
  let W : Set (PDE.Vec d) := Metric.closedBall 0 (M + R)
  let Q : Set (Record d) := ⋃ h ∈ Finset.range (m + 1),
    {q : Record d | q.date = h ∧ c.IsRecord q ∧ (c.cluster q ∩ W).Nonempty}
  have hQ : Q.Finite := (Finset.finite_toSet _).biUnion fun h _ =>
    records_finite_near c hd hr h Metric.isBounded_closedBall
  have howner : ∀ e ∈ pendingMeeting V (c.pendingNext m), e.owner ∈ Q := by
    rintro e ⟨he, x, hxe, hxV⟩
    obtain ⟨hrec, hdate, _⟩ := UpdateRecords.activeAfter_record (recMeas_owner_active c m he)
    obtain ⟨y, hy, hxy⟩ := hclu e he x hxe
    refine mem_iUnion₂.mpr ⟨e.owner.date, Finset.mem_range.mpr (Nat.lt_succ_of_le hdate),
      rfl, hrec, y, hy, ?_⟩
    have h1 : dist y x ≤ PDE.vecEuclideanNorm (y - x) := UpdateRecords.dist_le_euclidean _ _
    have h2 : PDE.vecEuclideanNorm (y - x) = PDE.vecEuclideanNorm (x - y) :=
      PDE.vecEuclideanNorm_sub_comm _ _
    have h3 : dist x 0 ≤ M := Metric.mem_closedBall.mp (hM hxV)
    have h4 := dist_triangle y x 0
    rw [Metric.mem_closedBall]
    linarith only [h1, h2, h3, h4, hxy]
  have hS1 : (⋃ q ∈ Q, {e ∈ c.continuing m | e.owner = q}).Finite := by
    refine hQ.biUnion fun q hq => ?_
    obtain ⟨_, _, _, hrec, _⟩ := mem_iUnion₂.mp hq
    exact (continuing_owner_subsingleton c hd hr m hrec).finite
  by_cases h9 : 9 ≤ m + 1
  · let A : Set (CandBall d) :=
      {α ∈ c.candidates (c.activeAfter m) m | ‖α.center‖ ≤ M + 6 * (cRad d * u)}
    have hA : A.Finite := (hcand h9).finite_centers _
    have hS2 : ((Q ×ˢ A).image fun p : Record d × CandBall d =>
        (⟨PendingKind.omit, p.1, p.2.center, 6 * (cRad d * p.2.radius)⟩ : PendingEntry d)).Finite :=
      (hQ.prod hA).image _
    refine (hS1.union hS2).subset ?_
    intro e hmeet
    obtain ⟨he, x, hxe, hxV⟩ := hmeet
    rcases he with hcont | hom
    · exact Or.inl (mem_iUnion₂.mpr ⟨e.owner, howner e ⟨Or.inl hcont, x, hxe, hxV⟩, hcont, rfl⟩)
    · obtain ⟨_, α, hα, _, q, _, rfl⟩ := hom
      refine Or.inr ⟨(q, α), ⟨howner _ ⟨Or.inr ⟨h9, α, hα, ‹_›, q, ‹_›, rfl⟩, x, hxe, hxV⟩, hα, ?_⟩, rfl⟩
      have hrad := ((hcand h9).1 α hα).2.1
      have hcr : 0 ≤ cRad d := by unfold cRad; positivity
      have hxe' : PDE.vecEuclideanNorm (x - α.center) < 6 * (cRad d * α.radius) := hxe
      have h1 : dist α.center x ≤ PDE.vecEuclideanNorm (α.center - x) :=
        UpdateRecords.dist_le_euclidean _ _
      have h2 : PDE.vecEuclideanNorm (α.center - x) = PDE.vecEuclideanNorm (x - α.center) :=
        PDE.vecEuclideanNorm_sub_comm _ _
      have h3 : ‖x‖ ≤ M := by simpa only [Metric.mem_closedBall, dist_zero_right] using hM hxV
      have h4 : ‖α.center‖ ≤ dist α.center x + ‖x‖ := by
        simpa only [dist_zero_right] using dist_triangle α.center x 0
      have h5 : cRad d * α.radius ≤ cRad d * u := mul_le_mul_of_nonneg_left hrad hcr
      linarith only [h1, h2, h3, h4, h5, hxe']
  · refine hS1.subset ?_
    intro e hmeet
    obtain ⟨he, x, hxe, hxV⟩ := hmeet
    rcases he with hcont | hom
    · exact mem_iUnion₂.mpr ⟨e.owner, howner e ⟨Or.inl hcont, x, hxe, hxV⟩, hcont, rfl⟩
    · exact absurd hom.1 h9

end IsotropicDrift.Construction

end
