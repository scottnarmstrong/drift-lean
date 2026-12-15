/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Holes
public import IsotropicDrift.Construction.Enlargement
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Proofs.Excess.NearIdentity
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Proofs.Holes.HolesAreComponents
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.Enlargement.ConstructionTheorems
import IsotropicDrift.Proofs.Hierarchy.HalfVolume
import IsotropicDrift.Proofs.GeometryLinks.Links

/-! # The geometric statements of Section 7 at the admissible scales -/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The conclusions of `d.bigobstacle`, `p.enlargement` and `p.fixed` which Section 12 uses. -/
structure GeometryFacts {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) :
    Prop where
  roots : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
    (∃ β ∈ H, D.rootCenter = β.center ∧ D.rootRadius = 3 * (cRad d * β.radius)) ∧
      D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius)
  disjoint : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ∀ D ∈ holeSet H, ∀ D' ∈ holeSet H, (D.carrier ∩ D'.carrier).Nonempty → D = D'
  nesting : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    oldObstacleSet H ⊆ ballUnion 2.6 H
  removed : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ballsUnion (removedBalls H n) ⊆ ballUnion 1.51 H ∧
      ballUnion 1.51 H ⊆ ⋃ D ∈ holeSet H, D.carrier
  chain : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S (n + 1) H →
    ∀ i : Fin 7, wSet n H i.castSucc ⊆ wSet n H i.succ
  obstacle : ObstacleFacts S
  half : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H → ∀ (y : Vec d) (s : ℝ),
    0 < s → ∀ θ : ℝ, 1 ≤ θ → θ ≤ 6 * cRad d * cAttach d →
    (∀ β ∈ H, (eBall β.center (θ * β.radius) ∩ eBall y s).Nonempty → θ * β.radius ≤ s / 4) →
    volume (eBall y s) / 2 ≤ volume (eBall y s \ ballUnion θ H)
  vext : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    (closure (oldObstacleSet H))ᶜ =ᵐ[volume] (oldObstacleSet H)ᶜ

/-- The facts hold at all admissible scales. -/
theorem forHierarchyScales_geometryFacts (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => GeometryFacts S := by
  have h1 := hole_roots (d := d) hd
  have h2 := holes_are_components (d := d) hd
  have h3 := obstacle_nesting (d := d) hd
  have h4 := removed_subset_holes (d := d) hd
  have h5 : ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S (n + 1) H →
        (∀ i : Fin 8, IsOpen (wSet n H i)) ∧
          (∀ i : Fin 7, wSet n H i.castSucc ⊆ wSet n H i.succ) ∧
          wSet n H 0 = ballsUnion (removedBalls H n) ∧
          wSet n H 7 = ballsUnion (removedBalls H (n + 1)) := enlargement_chain (d := d) hd
  have h6 := forHierarchyScales_obstacleFacts (d := d) hd
  have h7 := hierarchy_half_volume (d := d) hd
  have h8 := Vext_ae_eq_compl_oldObstacle (d := d) hd
  have h := forHierarchyScales_and h1 (forHierarchyScales_and h2 (forHierarchyScales_and h3
    (forHierarchyScales_and h4 (forHierarchyScales_and h5
      (forHierarchyScales_and h6 (forHierarchyScales_and h7 h8))))))
  refine forHierarchyScales_mono (fun K α S h => ?_) h
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := h
  refine ⟨fun n H hH D hD => ?_, fun n H hH D hD D' hD' hne => ?_,
    fun n H hH => (q3 n H hH).2.1, q4, fun n H hH => (q5 n H hH).2.1, q6, q7, q8⟩
  · obtain ⟨⟨β, hβ, hc, hr, _⟩, _, _, hsub⟩ := q1 n H hH D hD
    exact ⟨⟨β, hβ, hc, hr⟩, hsub⟩
  · obtain ⟨⟨himage, hinj⟩, _⟩ := q2 n H hH
    have hm : D.carrier ∈ components (fixedObstacle 2.50 (holeList H)) :=
      himage ▸ mem_image_of_mem _ hD
    have hm' : D'.carrier ∈ components (fixedObstacle 2.50 (holeList H)) :=
      himage ▸ mem_image_of_mem _ hD'
    refine hinj hD hD' ?_
    obtain ⟨x, _, hx⟩ := hm
    obtain ⟨x', _, hx'⟩ := hm'
    obtain ⟨u, hu, hu'⟩ := hne
    rw [← hx] at hu ⊢
    rw [← hx'] at hu' ⊢
    rw [connectedComponentIn_eq hu, connectedComponentIn_eq hu']

end IsotropicDrift.Construction

end
