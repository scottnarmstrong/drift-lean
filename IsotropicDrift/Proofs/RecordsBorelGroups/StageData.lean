/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.Cover
public import IsotropicDrift.Construction.RepairBasics
public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Foundations.MeasFields.Vector
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy

/-!
# The measurable data of a random history of the repair (Section 13)

The merges and tests of step `n` of the repair read, at the stages `k ≤ n`, the good events, the
labels, the pending base balls, the density, the residual of the updated pair and the retained
balls of the two fixed obstacles of the labels.  `RbgData` records that these are measurable
functions of the parameter; it is derived for a run from the induction hypothesis.
-/

@[expose] public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The measurability of the inputs of the repair for a random history `c`, through stage
`n`. -/
structure RbgData (p : ConstructionParams d) (c : Ω → RepairCtx d) (n : ℕ) : Prop where
  par : ∀ ω, (c ω).p = p
  good : ∀ k ≤ n, ∀ w, Measurable fun ω => (c ω).good k w
  adm : ∀ k ≤ n, ∀ ω, IsAdmissibleHierarchy p.S k ((c ω).st k).labels
  labels : ∀ k ≤ n, RbgListed fun ω => ((c ω).st k).labels
  pending : ∀ k ≤ n, ∀ x : PDE.Vec d,
    Measurable fun ω => ∃ e ∈ ((c ω).st k).pending, x ∈ eBall e.baseCenter e.baseRadius
  rho : ∀ k ≤ n, ∀ x : PDE.Vec d, Measurable fun ω => ((c ω).st k).fields.rho x
  rho_cont : ∀ k ≤ n, ∀ ω, Continuous ((c ω).st k).fields.rho
  rho_pos : ∀ k ≤ n, ∀ ω x, 0 < ((c ω).st k).fields.rho x
  residual : ∀ k ≤ n, MeasVecField fun ω => (c ω).eNew k
  holeCover : ∀ k ≤ n, ∃ C : RbgCover Ω d,
    ∀ ω, C.balls ω = obstacleBalls 2.50 (holeList ((c ω).st k).labels)
  oldCover : ∀ k ≤ n, ∃ C : RbgCover Ω d,
    ∀ ω, C.balls ω = obstacleBalls 2.50 (nominalList ((c ω).st k).labels)

variable {p : ConstructionParams d} {c : Ω → RepairCtx d} {n : ℕ}

namespace RbgData

/-- The union of the pending base balls is a random open set. -/
theorem rbgOpen_pendingBases (H : RbgData p c n) {k : ℕ} (hk : k ≤ n) :
    RbgOpen fun ω => ⋃ e ∈ ((c ω).st k).pending, eBall e.baseCenter e.baseRadius := by
  refine ⟨fun ω => isOpen_biUnion fun e _ => rbg_isOpen_eBall _ _, fun x => ?_⟩
  have he : (fun ω => x ∈ ⋃ e ∈ ((c ω).st k).pending, eBall e.baseCenter e.baseRadius) =
      fun ω => ∃ e ∈ ((c ω).st k).pending, x ∈ eBall e.baseCenter e.baseRadius := by
    funext ω
    simp only [mem_iUnion, exists_prop]
  rw [he]
  exact H.pending k hk x

/-- The region `I_k(B)` of a random open set is a random open set. -/
theorem rbgOpen_regionAt (H : RbgData p c n) {k : ℕ} (hk : k ≤ n)
    {B : Ω → Set (PDE.Vec d)} (hB : RbgOpen B) :
    RbgOpen fun ω => (c ω).regionAt k (B ω) := by
  obtain ⟨C, hC⟩ := H.holeCover k hk
  refine C.rbgOpen_region (fun ω => ?_) hB
  change holeSet ((c ω).st k).labels = _
  rw [hC ω]
  rfl

/-- The pending material of stage `k` is a random open set. -/
theorem rbgOpen_pendingMaterial (H : RbgData p c n) {k : ℕ} (hk : k ≤ n) :
    RbgOpen fun ω => pendingMaterial ((c ω).holes k) ((c ω).st k).pending := by
  have he : (fun ω => pendingMaterial ((c ω).holes k) ((c ω).st k).pending) =
      fun ω => (c ω).regionAt k
        (⋃ e ∈ ((c ω).st k).pending, eBall e.baseCenter e.baseRadius) := by
    funext ω
    exact rbg_pendingMaterial_eq _ _
  rw [he]
  exact H.rbgOpen_regionAt hk (H.rbgOpen_pendingBases hk)

/-- The old obstacle of stage `k` is a random open set. -/
theorem rbgOpen_oldObstacle (H : RbgData p c n) {k : ℕ} (hk : k ≤ n) :
    RbgOpen fun ω => oldObstacle (c ω).p ((c ω).st k).labels := by
  obtain ⟨C, hC⟩ := H.oldCover k hk
  have he : (fun ω => oldObstacle (c ω).p ((c ω).st k).labels) =
      fun ω => ballsUnion (C.balls ω) := by
    funext ω
    rw [hC ω]
    rfl
  rw [he]
  exact C.rbgOpen_union

end RbgData

end IsotropicDrift.Proofs.RecordsBorelGroups

end
