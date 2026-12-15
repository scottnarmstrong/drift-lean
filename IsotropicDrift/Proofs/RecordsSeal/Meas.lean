/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.Excess.ResidualMeas
import IsotropicDrift.Proofs.UnitB.CoeffTheta

/-!
# `p.records`: openness and measurability of the sets of the repair (Section 13)

The regions `I_n(B)`, the mask `𝒫_n^-`, the pending material `⋃𝒫_t`, the zone `𝒩_t` and the repair
balls are open (unions of open balls and of the carriers of the holes); the core exterior is a Borel
set when the group has finitely many cores.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

theorem recordsSeal_isOpen_region {D : Set (Hole d)} (hD : ∀ h ∈ D, IsOpen h.carrier)
    {B : Set (PDE.Vec d)} (hB : IsOpen B) : IsOpen (region D B) := by
  unfold region
  exact hB.union (isOpen_biUnion fun h hh => isOpen_iUnion fun _ => hD h hh)

theorem recordsSeal_isOpen_pending {D : Set (Hole d)} (hD : ∀ h ∈ D, IsOpen h.carrier)
    (Pend : Set (PendingEntry d)) : IsOpen (pendingMaterial D Pend) := by
  unfold pendingMaterial
  exact isOpen_biUnion fun e _ => recordsSeal_isOpen_region hD (isOpen_eBall _ _)

theorem recordsSeal_isOpen_mask (c : RepairCtx d) (n : ℕ)
    (hD : ∀ h ∈ c.holes n, IsOpen h.carrier) : IsOpen (c.mask n) := by
  have : c.mask n = ⋃ q ∈ c.activeAfter n, ⋃ B ∈ {B | c.IsBase q (n + 1) B}, c.regionAt n B := by
    ext x
    simp only [RepairCtx.mask, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [this]
  refine isOpen_biUnion fun q _ => isOpen_biUnion fun B hB => ?_
  obtain ⟨y, r, -, rfl⟩ := hB
  exact recordsSeal_isOpen_region hD (isOpen_eBall _ _)

theorem recordsSeal_isOpen_newRegion (c : RepairCtx d) (n : ℕ) : IsOpen (c.newRegion n) := by
  unfold RepairCtx.newRegion
  exact isOpen_biUnion fun γ _ => isOpen_biUnion fun α _ => isOpen_eBall _ _

theorem recordsSeal_isOpen_repairBall (γ : GroupBall d) : IsOpen (repairBall γ) :=
  isOpen_eBall _ _

theorem recordsSeal_measurable_coreExterior (γ : GroupBall d) (h : (groupCores γ).Finite) :
    MeasurableSet (coreExterior γ) := by
  have hcl : IsClosed (⋃ co ∈ groupCores γ, closedEBall co.center co.radius) := by
    refine h.isClosed_biUnion fun co _ => ?_
    exact isClosed_le (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  exact (recordsSeal_isOpen_repairBall γ).measurableSet.diff hcl.measurableSet

/-- The residual `e'_t` of the updated pair has a.e. strongly measurable norm. -/
theorem recordsSeal_eNew_aesm (c : RepairCtx d) (n : ℕ) (hω : InRealizationSpace c.p.Lam c.ω)
    (hrep : (c.upd n).IsRepresentative) :
    AEStronglyMeasurable (fun x => PDE.vecEuclideanNorm (c.eNew n x)) volume :=
  aestronglyMeasurable_residual hω (st := ⟨c.upd n, ∅, ∅⟩) hrep (c.p.S.m (n + 1))

theorem recordsSeal_theta_eNew_aesm (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hfin : γ.ancestry.Finite) (hω : InRealizationSpace c.p.Lam c.ω)
    (hrep : (c.upd n).IsRepresentative) :
    AEStronglyMeasurable (fun x => PDE.vecEuclideanNorm (c.theta n γ x • c.eNew n x)) volume := by
  simp_rw [PDE.vecEuclideanNorm_smul]
  exact (continuous_theta c n hfin).abs.aestronglyMeasurable.mul (recordsSeal_eNew_aesm c n hω hrep)

end IsotropicDrift.Construction.RecordsSeal

end
