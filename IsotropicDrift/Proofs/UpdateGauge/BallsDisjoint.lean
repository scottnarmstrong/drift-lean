/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GeometryInterface
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.UpdateResidual.Geometry

/-!
# The balls `B_{1.8 r_D}(x_D)` of one generation are disjoint

`p.update`, Step 1 (Section 11), cited to Definition `d.hierarchy`(i): two distinct holes of
the same root generation have disjoint balls `B_{1.8 r_D}(x_D)`. The root radius is
`r_D = 3 r̂_β`, `r̂_β = C_rad r̃_β`, and the centres of distinct labels of one generation are
`R_sep (r̃_β + r̃_{β'}) ≥ 24 C_rad (r̃_β + r̃_{β'})` apart.
-/

public section

open Set

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- Two balls whose centres are at least the sum of the radii apart are disjoint. -/
private theorem eBall_disjoint_of_le {x y : Vec d} {r s : ℝ}
    (h : r + s ≤ vecEuclideanNorm (x - y)) : Disjoint (eBall x r) (eBall y s) := by
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  have h₁ : vecEuclideanNorm (z - x) < r := hz
  have h₂ : vecEuclideanNorm (z - y) < s := hz'
  have ht := euclidean_dist_triangle x z y
  rw [vecEuclideanNorm_sub_comm x z] at ht
  linarith only [h, ht, h₁, h₂]

/-- **`d.hierarchy`(i), disjointness of the balls of one generation** (Section 11): for an
admissible hierarchy at a large base scale, two distinct holes of the same root generation have
disjoint balls `B_{1.8 r_D}(x_D)`. -/
theorem update_hole_balls_disjoint (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ)
      (H : Set (Label d)), IsAdmissibleHierarchy T n H →
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      ∀ D ∈ holes p H, ∀ D' ∈ holes p H, D ≠ D' → holeGen p H D = holeGen p H D' →
        Disjoint (eBall D.rootCenter (1.8 * D.rootRadius))
          (eBall D'.rootCenter (1.8 * D'.rootRadius)) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (holeGen_spec hd) (updRes_geometry hd)))
  intro K α T ⟨hRoots, hGen, hGeom⟩ E η Λ n H hH
  dsimp only
  intro D hD D' hD' hne hgen
  obtain ⟨⟨β, hβ, hc, hr, hβg⟩, -⟩ := hRoots n H hH D hD
  obtain ⟨⟨β', hβ', hc', hr', hβg'⟩, -⟩ := hRoots n H hH D' hD'
  have hkD := (hGen n H hH D hD).2 _ hβg
  have hkD' := (hGen n H hH D' hD').2 _ hβg'
  have hgen' : β.generation = β'.generation := by
    have : holeRootGen H D = holeRootGen H D' := hgen
    rw [hkD, hkD', this]
  have hpos := (hH.1.1 β hβ).1
  have hpos' := (hH.1.1 β' hβ').1
  have hcr := cRad_pos d
  have hβne : β ≠ β' := by
    intro heq
    subst heq
    have hG := hGeom E η Λ n ⟨FieldPair.one, H, ∅⟩ hH
    refine Set.disjoint_left.mp (hG.disjoint D hD D' hD' hne)
      (hG.hole D hD).2.1 ?_
    rw [hc.trans hc'.symm]
    exact (hG.hole D' hD').2.1
  have hsep := hH.2.1 β hβ β' hβ' hβne hgen'
  rw [hc, hc', hr, hr']
  refine eBall_disjoint_of_le ?_
  have hK := K.rSep_ge
  nlinarith [mul_pos hcr (add_pos hpos hpos')]

/-- The root generation of a hole of an admissible hierarchy at stage `n` lies in `[9, n]`
(Definition `d.hierarchy`: the generations of the labels are `9 ≤ k ≤ n`; Section 7). -/
theorem update_hole_gen_bounds (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ)
      (H : Set (Label d)), IsAdmissibleHierarchy T n H →
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      ∀ D ∈ holes p H, 9 ≤ holeGen p H D ∧ holeGen p H D ≤ n := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd) (holeGen_spec hd))
  intro K α T ⟨hRoots, hGen⟩ E η Λ n H hH
  dsimp only
  intro D hD
  obtain ⟨⟨β, hβ, -, -, hβg⟩, -⟩ := hRoots n H hH D hD
  have hk := (hGen n H hH D hD).2 _ hβg
  have h := hH.1.1 β hβ
  have : holeGen ⟨K, E, α, T, η, Λ⟩ H D = β.generation := hk.symm
  rw [this]
  exact ⟨h.2.1, h.2.2⟩

end IsotropicDrift.Construction

end
