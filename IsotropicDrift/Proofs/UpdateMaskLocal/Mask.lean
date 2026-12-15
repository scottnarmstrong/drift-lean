/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMaskLocal.Records
import IsotropicDrift.Proofs.UpdateRecords.Mask
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# The mask near a set (Section 11)

Under `MaskAgree c c' W R n` with `1240 u_n ≤ R`, `u_n = √d N_{n+8} r_n`, the masks `𝒫_n^-` of the
two histories agree on `W`: a point of `W` in the region of the base of an active record has the
raw cluster of the record within `840 u_n`, so the record is active in both histories, and the
holes meeting the region are rooted within `r_n` of `W`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace MaskAgree

variable {c c' : RepairCtx d} {W : Set (PDE.Vec d)} {R : ℝ} {n : ℕ} (A : MaskAgree c c' W R n)

include A

theorem maskUnit_eq : c'.maskUnit n = c.maskUnit n :=
  congrArg (fun q : ConstructionParams d => Real.sqrt d * (q.S.capN (n + 8) : ℝ) * q.S.r n) A.p

/-- A point of `W` in the mask of `c` is in the mask of `c'`, if `R ≥ 1240 u_n`. -/
theorem mem_mask_of_mem (hR : 1240 * c.maskUnit n ≤ R) {x : PDE.Vec d} (hx : x ∈ W)
    (hm : x ∈ c.mask n) : x ∈ c'.mask n := by
  have hu := A.maskUnit_pos (n := n)
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) A.dim
  obtain ⟨q, hqa, B, hB, hxr⟩ := hm
  obtain ⟨hrec, hqn, _⟩ := UpdateRecords.activeAfter_record hqa
  have hbpos := A.bRad_pos_of q.date
  have hAq := A.aRad_le_unit hqn
  obtain ⟨k, hk⟩ := UpdateRecords.IsRecord.cluster_nonempty hrec hbpos
  have hnr := hierarchy_radius_pos c.p.S n
  have hun := A.unit_ge_radius (le_refl n)
  have hhole := A.scales.facts.holeFacts n (c.st n) (A.adm n le_rfl)
  have hbase (v : PDE.Vec d) (hv : v ∈ B) :
      PDE.vecEuclideanNorm (v - k) ≤ 3.2 * c.aRad q.date :=
    UpdateRecords.base_near_cluster hd hqa hbpos hB hv hk
  -- the cluster point `k` is within `840 u_n` of `x`
  have hxk : PDE.vecEuclideanNorm (x - k) < 840 * c.maskUnit n := by
    rcases hxr with hxB | hxH
    · have := hbase x hxB
      linarith only [this, hAq, hu]
    · obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hxH
      obtain ⟨⟨v, hvD, hvB⟩, hxD⟩ := mem_iUnion.mp hxD
      obtain ⟨_, _, _, hsub, hrad, _⟩ := hhole.hole D hD
      have h1 : PDE.vecEuclideanNorm (x - D.rootCenter) < 1.85 * D.rootRadius := hsub hxD
      have h2 : PDE.vecEuclideanNorm (v - D.rootCenter) < 1.85 * D.rootRadius := hvD
      have h3 := norm_sub_triangle x D.rootCenter v
      have h4 := PDE.vecEuclideanNorm_sub_comm D.rootCenter v
      have h5 := hbase v hvB
      have h6 := norm_sub_triangle x v k
      linarith only [h1, h2, h3, h4, h5, h6, hrad, hAq, hun, hu]
  have hnear : RecNear W (840 * c.maskUnit n) k := by
    refine ⟨x, hx, ?_⟩
    have := UpdateRecords.dist_le_euclidean k x
    rw [PDE.vecEuclideanNorm_sub_comm] at this
    linarith only [this, hxk]
  have hq' : q ∈ c'.activeAfter n :=
    A.active_transfer hqa hk hnear (by linarith only [hR, hu])
  refine ⟨q, hq', B, (A.recIsBase_iff q (n + 1) B).mpr hB, ?_⟩
  rcases hxr with hxB | hxH
  · exact Or.inl hxB
  obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hxH
  obtain ⟨hne, hxD⟩ := mem_iUnion.mp hxD
  obtain ⟨_, hroot, _, hsub, hrad, _⟩ := hhole.hole D hD
  have hroot' : PDE.vecEuclideanNorm (x - D.rootCenter) < 1.85 * D.rootRadius := hsub hxD
  have hnearD : RecNear W (c.p.S.r n) D.rootCenter := by
    refine ⟨x, hx, ?_⟩
    have := UpdateRecords.dist_le_euclidean D.rootCenter x
    rw [PDE.vecEuclideanNorm_sub_comm] at this
    linarith only [this, hroot', hrad, hnr]
  have hD' : D ∈ c'.holes n :=
    A.hole_mem le_rfl hD hnearD (by linarith only [hR, hun, hu])
  exact Or.inr (mem_iUnion₂.mpr ⟨D, hD', mem_iUnion.mpr ⟨hne, hxD⟩⟩)

/-- **The mask near a set** (Section 11): the masks `𝒫_n^-` of two histories agree on `W` if the data
agree within `R ≥ 1240 u_n` of `W`. -/
theorem mask_iff (hR : 1240 * c.maskUnit n ≤ R) {x : PDE.Vec d} (hx : x ∈ W) :
    x ∈ c.mask n ↔ x ∈ c'.mask n :=
  ⟨A.mem_mask_of_mem hR hx, A.symm.mem_mask_of_mem (by rwa [A.maskUnit_eq]) hx⟩

theorem mask_inter_eq (hR : 1240 * c.maskUnit n ≤ R) : c.mask n ∩ W = c'.mask n ∩ W :=
  Set.ext fun _ => ⟨fun h => ⟨(A.mask_iff hR h.2).mp h.1, h.2⟩,
    fun h => ⟨(A.mask_iff hR h.2).mpr h.1, h.2⟩⟩

end MaskAgree

end IsotropicDrift.Construction

end
