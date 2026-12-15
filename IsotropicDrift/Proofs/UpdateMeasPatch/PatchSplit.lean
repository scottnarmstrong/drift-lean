/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Geometry
import IsotropicDrift.Proofs.UpdateMeasPatch.ActiveUnion

/-!
# The hole `D` splits the components of `U'` (Section 11)

Distinct holes are disjoint, so every component of `⋃U'` lies in `D` or misses it, and
`closure D ⊆ B_{1.65}`.  These are the facts on `D` used to express the sweep of `l.patch`
through the canonical active union.
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA PDE

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d}

/-- Distinct holes are disjoint. -/
theorem patchHole_disjoint (G : PatchGeom κ p n H tr D) {D' D'' : Hole d}
    (h' : D' ∈ holes p H) (h'' : D'' ∈ holes p H) (hne : D'' ≠ D') :
    Disjoint D'.carrier D''.carrier := by
  rw [disjoint_left]
  intro x hx hx'
  rcases le_total (holeGen p H D') (holeGen p H D'') with h | h
  · have h0 := G.zero_on D' h' D'' h'' hne h hx'
    have h1 := G.eq_one D' h' hx
    rw [h1] at h0
    exact one_ne_zero h0
  · have h0 := G.zero_on D'' h'' D' h' hne.symm h hx
    have h1 := G.eq_one D'' h'' hx'
    rw [h1] at h0
    exact one_ne_zero h0

/-- Every component of `⋃U'` lies in `D` or misses it. -/
theorem patch_component_split (G : PatchGeom κ p n H tr D) :
    ∀ x ∈ ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩),
      connectedComponentIn
          (ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) x ⊆
        D.carrier ∨
      Disjoint (connectedComponentIn
          (ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) x)
        D.carrier := by
  intro x _
  set C := connectedComponentIn
    (ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) x with hC
  rcases (C ∩ D.carrier).eq_empty_or_nonempty with h | h
  · exact Or.inr (disjoint_iff_inter_eq_empty.2 h)
  left
  have hcov : C ⊆ D.carrier ∪ ⋃ D' ∈ {D' ∈ holes p H | D' ≠ D}, D'.carrier := by
    intro z hz
    obtain ⟨D', hD', hzD⟩ := mem_iUnion₂.1 (G.outer (connectedComponentIn_subset _ _ hz))
    by_cases hDD : D' = D
    · exact Or.inl (hDD ▸ hzD)
    · exact Or.inr (mem_biUnion (x := D')
        (show D' ∈ {D' ∈ holes p H | D' ≠ D} from ⟨hD', hDD⟩) hzD)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (G.isOpen_hole D G.mem) (isOpen_biUnion fun D' hD' => G.isOpen_hole D' hD'.1) ?_ hcov h
  rw [disjoint_iUnion₂_right]
  exact fun D' hD' => patchHole_disjoint G G.mem hD'.1 hD'.2

/-- `D ⊆ B_{1.65 r_D}(x_D)`. -/
theorem patch_ball165_of_mem (G : PatchGeom κ p n H tr D) {x : Vec d} (hx : x ∈ D.carrier) :
    x ∈ eBall D.rootCenter (1.65 * D.rootRadius) := by
  have h : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius :=
    G.subset_ball D G.mem hx
  have hr := G.radius_pos D G.mem
  change vecEuclideanNorm (x - D.rootCenter) < 1.65 * D.rootRadius
  linarith only [h, hr]

/-- `closure D ⊆ B_{1.65 r_D}(x_D)`. -/
theorem patch_closure_subset (G : PatchGeom κ p n H tr D) :
    closure D.carrier ⊆ eBall D.rootCenter (1.65 * D.rootRadius) := by
  have hcl : IsClosed {y : Vec d | vecEuclideanNorm (y - D.rootCenter) ≤ 1.01 * D.rootRadius} :=
    isClosed_le (show Continuous fun y : Vec d => vecEuclideanNorm (y - D.rootCenter) by
      unfold vecEuclideanNorm vecNormSq vecDot
      fun_prop) continuous_const
  have hsub : closure D.carrier ⊆
      {y : Vec d | vecEuclideanNorm (y - D.rootCenter) ≤ 1.01 * D.rootRadius} :=
    closure_minimal (fun y hy => by
      have h : vecEuclideanNorm (y - D.rootCenter) < 1.01 * D.rootRadius :=
        G.subset_ball D G.mem hy
      exact h.le) hcl
  intro y hy
  have hr := G.radius_pos D G.mem
  have h : vecEuclideanNorm (y - D.rootCenter) ≤ 1.01 * D.rootRadius := hsub hy
  change vecEuclideanNorm (y - D.rootCenter) < 1.65 * D.rootRadius
  linarith only [h, hr]

end IsotropicDrift.Proofs.UpdateMeasPatch

end
