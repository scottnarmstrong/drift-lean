/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMaskLocal.Selection
public import IsotropicDrift.Proofs.UpdateMaskLocal.Cluster
public import IsotropicDrift.Proofs.UpdateMaskLocal.Active
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Witness

/-!
# Records and clusters meeting a set (Section 11)

* `RepairCtx.clusterDiam_iff_local`: a raw cluster of date `h` meeting `Y` has diameter at most
  `A_h` iff the component, through a ball meeting `Y`, of the union of the balls `B_{b_h}(x)` over
  the failure sites `x ∈ Y^{(A_h + 3 b_h)}` has diameter at most `A_h`.
* `MaskAgree.recordsOfDate_meeting_eq`, `activeAfter_meeting_eq`: the records of date `n` and the
  records active after output `n` whose raw clusters meet `W` agree, if `R ≥ 401 u_n`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **The local component of a raw cluster** (Section 11). The raw cluster `K = clusterSet h S` of
date `h` meets `Y`; it is a cluster of diameter at most `A_h` iff the component of a site `x₀ ∈ S`
with a ball meeting `Y`, among the failure sites within `A_h + 3 b_h` of `Y`, has diameter at most
`A_h`. -/
theorem RepairCtx.clusterDiam_iff_local (c : RepairCtx d) {h : ℕ} {S Y : Set (PDE.Vec d)}
    (hb : 0 < c.bRad h) (hA : 0 ≤ c.aRad h) (hS : c.IsRawSites h S) {x₀ y₀ : PDE.Vec d}
    (hx₀ : x₀ ∈ S) (hy₀ : y₀ ∈ Y) (hxy : PDE.vecEuclideanNorm (y₀ - x₀) < c.bRad h) :
    (∀ y ∈ c.clusterSet h S, ∀ y' ∈ c.clusterSet h S,
        PDE.vecEuclideanNorm (y - y') ≤ c.aRad h) ↔
      ∀ u ∈ MaskLocUnion (MaskLocComp (c.failureSites h ∩ MaskLocNear Y (c.aRad h + 3 * c.bRad h))
          (c.bRad h) x₀) (c.bRad h),
        ∀ u' ∈ MaskLocUnion (MaskLocComp (c.failureSites h ∩ MaskLocNear Y (c.aRad h + 3 * c.bRad h))
          (c.bRad h) x₀) (c.bRad h), PDE.vecEuclideanNorm (u - u') ≤ c.aRad h := by
  have hSeq : S = MaskLocComp (c.failureSites h) (c.bRad h) x₀ := UpdateRecords.IsRawSites.eq_reach hS hx₀
  have hx₀F : x₀ ∈ c.failureSites h := UpdateRecords.IsRawSites.subset hS hx₀
  rw [← maskLoc_cluster_diam_iff hb hA hx₀F hy₀ hxy]
  rw [hSeq]
  rfl

namespace MaskAgree

variable {c c' : RepairCtx d} {W : Set (PDE.Vec d)} {R : ℝ} {n : ℕ} (A : MaskAgree c c' W R n)

include A

theorem recordsOfDate_transfer_meeting (hR : 401 * c.maskUnit n ≤ R) {q : Record d}
    (hq : q ∈ c.recordsOfDate n) (hm : (c.cluster q ∩ W).Nonempty) :
    q ∈ c'.recordsOfDate n ∧ (c'.cluster q ∩ W).Nonempty := by
  have hu := A.maskUnit_pos (n := n)
  obtain ⟨p, hp, hpW⟩ := hm
  exact ⟨A.recordsOfDate_transfer le_rfl hq hp (recNear_of_mem hpW hu) (by linarith only [hR]),
    p, by rwa [A.recCluster_eq], hpW⟩

/-- **The records of date `n` meeting `W`** (Section 11): they agree if the data agree within
`R ≥ 401 u_n` of `W`. -/
theorem recordsOfDate_meeting_eq (hR : 401 * c.maskUnit n ≤ R) :
    {q ∈ c.recordsOfDate n | (c.cluster q ∩ W).Nonempty} =
      {q ∈ c'.recordsOfDate n | (c'.cluster q ∩ W).Nonempty} := by
  ext q
  exact ⟨fun h => A.recordsOfDate_transfer_meeting hR h.1 h.2,
    fun h => A.symm.recordsOfDate_transfer_meeting (by rwa [A.maskUnit_eq]) h.1 h.2⟩

theorem activeAfter_transfer_meeting (hR : 401 * c.maskUnit n ≤ R) {q : Record d}
    (hq : q ∈ c.activeAfter n) (hm : (c.cluster q ∩ W).Nonempty) :
    q ∈ c'.activeAfter n ∧ (c'.cluster q ∩ W).Nonempty := by
  have hu := A.maskUnit_pos (n := n)
  obtain ⟨p, hp, hpW⟩ := hm
  exact ⟨A.active_transfer hq hp (recNear_of_mem hpW hu) (by linarith only [hR]),
    p, by rwa [A.recCluster_eq], hpW⟩

/-- **The active records meeting `W`** (Section 11): the records active after output `n` whose raw
clusters meet `W` agree, if the data agree within `R ≥ 401 u_n` of `W`. -/
theorem activeAfter_meeting_eq (hR : 401 * c.maskUnit n ≤ R) :
    {q ∈ c.activeAfter n | (c.cluster q ∩ W).Nonempty} =
      {q ∈ c'.activeAfter n | (c'.cluster q ∩ W).Nonempty} := by
  ext q
  exact ⟨fun h => A.activeAfter_transfer_meeting hR h.1 h.2,
    fun h => A.symm.activeAfter_transfer_meeting (by rwa [A.maskUnit_eq]) h.1 h.2⟩

end MaskAgree

end IsotropicDrift.Construction

end
