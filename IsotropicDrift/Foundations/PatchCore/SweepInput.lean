/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The prescribed family for the outward sweep

The outward sweep at Section 11 uses all components of
`U'` inside `D`. The current vanishes on the other holes.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

/-- The family from the compact correction formula of Section 11
is admissible for the outward sweep when the constructed current vanishes
on the other holes, as shown in Section 11. -/
theorem patch_outward_sweepInput {H : Set (Label d)} {D : Hole d}
    (hR : 0 < D.rootRadius)
    (hDb : D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    {Vs Us' : Set (Label d)}
    (hU' : ballsSet Us' ⊆ ⋃ D' ∈ holeSet H, D'.carrier)
    {J : Vec d → Vec d}
    (hJ : SweepSetting Us' D.rootCenter (1.65 * D.rootRadius) SweepDomain.outward J)
    (hJzero : ∀ D' ∈ holeSet H, D' ≠ D →
      ∀ᵐ x ∂volume, x ∈ D'.carrier → J x = 0) :
    let V := ballsSet Us'
    let VA := ⋃ x ∈ {x ∈ V | connectedComponentIn V x ⊆ D.carrier}, connectedComponentIn V x
    SweepInput Vs Us' D.rootCenter (1.65 * D.rootRadius) SweepDomain.outward VA J := by
  let V := ballsSet Us'
  let B := eBall D.rootCenter (1.65 * D.rootRadius)
  let X := {x ∈ V | connectedComponentIn V x ⊆ D.carrier}
  let VA := ⋃ x ∈ X, connectedComponentIn V x
  let F : Set (Set (Vec d)) := connectedComponentIn V '' X
  have hDclosed : closure D.carrier ⊆ B := by
    have hc : IsClosed (closedEBall D.rootCenter (1.01 * D.rootRadius)) :=
      isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const
    refine (closure_minimal (fun x hx => (show vecEuclideanNorm (x - D.rootCenter) < _ from
      hDb hx).le) hc).trans ?_
    intro x hx
    change vecEuclideanNorm (x - D.rootCenter) < 1.65 * D.rootRadius
    change vecEuclideanNorm (x - D.rootCenter) ≤ 1.01 * D.rootRadius at hx
    linarith only [hx, hR]
  have hVA : VA ⊆ D.carrier := by
    intro x hx
    obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp hx
    exact hy.2 hx
  have hV : V ⊆ ballsUnion (obstacleBalls 2.50 (holeList H)) := by
    intro x hx
    obtain ⟨D', hD', hx'⟩ := mem_iUnion₂.mp (hU' hx)
    exact component_subset hD'.1 hx'
  refine ⟨hJ, ⟨F, ?_, ?_, ?_⟩, fun _ => (closure_mono hVA).trans hDclosed⟩
  · rintro C ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx.1, subset_closure (hDclosed (subset_closure (hx.2
      (mem_connectedComponentIn hx.1))))⟩, rfl⟩
  · intro x hx hactive
    obtain ⟨D', hD', hxD'⟩ := mem_iUnion₂.mp (hU' hx.1)
    have hCx : connectedComponentIn V x ⊆ D'.carrier :=
      preconnected_subset_component hD'.1 isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans hV) (mem_connectedComponentIn hx.1) hxD'
    have hEq : D' = D := by
      by_contra hne
      obtain ⟨y, _, hsub, hpos⟩ := hactive
      have hnull : volume {z | z ∈ connectedComponentIn (ballsSet Vs) y ∧ J z ≠ 0} = 0 := by
        have hN : ∀ᵐ z ∂volume, ¬(z ∈ connectedComponentIn (ballsSet Vs) y ∧ J z ≠ 0) := by
          filter_upwards [hJzero D' hD' hne] with z hz hz'
          exact hz'.2 (hz (hCx (hsub hz'.1)))
        simpa only [not_not] using ae_iff.mp hN
      exact hpos.ne' hnull
    exact ⟨x, ⟨hx.1, hEq ▸ hCx⟩, rfl⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
      exact mem_sUnion.mpr ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    · intro hx
      obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := mem_sUnion.mp hx
      exact mem_iUnion₂_of_mem hy hxy

end IsotropicDrift.Foundations.PatchCore
