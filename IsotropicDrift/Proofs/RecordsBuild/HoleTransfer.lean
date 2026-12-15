/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Tactic.Linarith

/-!
# A hole through `u` of one hierarchy is a hole of another when the obstacles agree near `u`

If the retained balls of the two constructions that meet `B_r(u)` are the same and the holes through
`u` have root radius at most `r / 10`, a hole of one construction through `u` is a hole of the other,
with the same root and screen (Section 13: *consists of common balls and meets no other retained ball of
either*).
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A hole of `H` through `u` is a hole of `G` when the two retained families agree near `u`. -/
theorem mem_holeSet_of_agree' {H G : Set (Label d)} {u : PDE.Vec d} {r : ℝ}
    (hagree : ballsMeeting (eBall u r) (obstacleBalls 2.50 (holeList H)) =
      ballsMeeting (eBall u r) (obstacleBalls 2.50 (holeList G)))
    (hpos : ∀ R ∈ obstacleBalls 2.50 (holeList H), 0 < R.radius)
    (hsmall : ∀ D ∈ holeSet H, u ∈ D.carrier → 10 * D.rootRadius ≤ r ∧
      D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hsmall' : ∀ D ∈ holeSet G, u ∈ D.carrier → 10 * D.rootRadius ≤ r ∧
      D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hroot : ∀ C ∈ components (ballsUnion (obstacleBalls 2.50 (holeList G))),
      ∃ R, IsRootIn (obstacleBalls 2.50 (holeList G)) C R)
    {D : Hole d} (hD : D ∈ holeSet H) (hu : u ∈ D.carrier) : D ∈ holeSet G := by
  set Bs := obstacleBalls 2.50 (holeList H) with hBs
  set Bs' := obstacleBalls 2.50 (holeList G) with hBs'
  have near {E : Hole d} (hr : 10 * E.rootRadius ≤ r)
      (hc : E.carrier ⊆ eBall E.rootCenter (1.01 * E.rootRadius)) (hu : u ∈ E.carrier) :
      E.carrier ⊆ eBall u r := by
    intro v hv
    have h1 : PDE.vecEuclideanNorm (v - E.rootCenter) < 1.01 * E.rootRadius := hc hv
    have h2 : PDE.vecEuclideanNorm (u - E.rootCenter) < 1.01 * E.rootRadius := hc hu
    have h3 := euclidean_dist_triangle v E.rootCenter u
    rw [PDE.vecEuclideanNorm_sub_comm E.rootCenter u] at h3
    have h4 := PDE.vecEuclideanNorm_nonneg (v - E.rootCenter)
    change PDE.vecEuclideanNorm (v - u) < r
    linarith only [h1, h2, h3, h4, hr]
  have transfer {A B : Set (LBall d)} (h : ballsMeeting (eBall u r) A =
      ballsMeeting (eBall u r) B) {Q : LBall d} (hQ : Q ∈ A) {w : PDE.Vec d}
      (hwQ : w ∈ Q.ball) (hw : w ∈ eBall u r) : Q ∈ B :=
    (show Q ∈ ballsMeeting (eBall u r) B from h ▸ ⟨hQ, w, hwQ, hw⟩).1
  have hC : D.carrier = connectedComponentIn (ballsUnion Bs) u := (component_eq_at hD.1 hu).symm
  have hsmD := hsmall D hD hu
  have hDE : D.carrier ⊆ eBall u r := near hsmD.1 hsmD.2 hu
  have hsubG : D.carrier ⊆ ballsUnion Bs' := by
    intro v hv
    obtain ⟨Q, hQ, hvQ⟩ := mem_ballsUnion_iff.mp (component_subset hD.1 hv)
    exact mem_ballsUnion_iff.mpr ⟨Q, transfer hagree hQ hvQ (hDE hv), hvQ⟩
  have huG : u ∈ ballsUnion Bs' := hsubG hu
  set C' := connectedComponentIn (ballsUnion Bs') u with hC'
  have hC'comp : C' ∈ components (ballsUnion Bs') := ⟨u, huG, rfl⟩
  have huC' : u ∈ C' := mem_connectedComponentIn huG
  have hCC' : D.carrier ⊆ C' :=
    (component_preconnected hD.1).subset_connectedComponentIn hu hsubG
  obtain ⟨R', hR'⟩ := hroot C' hC'comp
  have hD' : (⟨C', R'.center, R'.radius⟩ : Hole d) ∈ holeSet G :=
    ⟨hC'comp, R', hR', rfl, rfl⟩
  have hsmD' := hsmall' _ hD' huC'
  have hC'E : C' ⊆ eBall u r := near hsmD'.1 hsmD'.2 huC'
  have hC'C : C' ⊆ D.carrier := by
    rw [hC]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn huC' fun v hv => ?_
    obtain ⟨Q, hQ, hvQ⟩ := mem_ballsUnion_iff.mp (connectedComponentIn_subset _ _ hv)
    exact mem_ballsUnion_iff.mpr ⟨Q, transfer hagree.symm hQ hvQ (hC'E hv), hvQ⟩
  have heq : C' = D.carrier := Subset.antisymm hC'C hCC'
  obtain ⟨hcomp, R, hR, hcen, hrad⟩ := hD
  have hRpos := hpos R hR.1
  have hcenter : R.center ∈ D.carrier := hR.2.2 (eBall_center_mem hRpos)
  have hRG : R ∈ Bs' := transfer hagree hR.1 (eBall_center_mem hRpos) (hDE hcenter)
  refine ⟨heq ▸ hC'comp, R, ⟨hRG, ?_, hR.2.2⟩, hcen, hrad⟩
  refine eq_empty_of_forall_notMem fun w ⟨hw, hwhigh⟩ => ?_
  obtain ⟨Q, hQ, hwQ⟩ := mem_ballsUnion_iff.mp hwhigh
  have hwE : w ∈ eBall u r := by
    have h1 : PDE.vecEuclideanNorm (w - R.center) < 2.4 * R.radius := hw
    have h2 : PDE.vecEuclideanNorm (u - D.rootCenter) < 1.01 * D.rootRadius := hsmD.2 hu
    rw [hcen, hrad, PDE.vecEuclideanNorm_sub_comm u] at h2
    have h3 := euclidean_dist_triangle w R.center u
    have h4 := hsmD.1
    rw [hrad] at h4
    change PDE.vecEuclideanNorm (w - u) < r
    linarith only [h1, h2, h3, h4, hRpos]
  have hQH : Q ∈ Bs := transfer hagree.symm hQ.1 hwQ hwE
  have hmem : w ∈ eBall R.center (2.4 * R.radius) ∩ higherUnion Bs R.label.generation :=
    ⟨hw, mem_ballsUnion_iff.mpr ⟨Q, ⟨hQH, hQ.2⟩, hwQ⟩⟩
  rw [hR.2.1] at hmem
  exact hmem

end IsotropicDrift.Construction

end
