/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
public import IsotropicDrift.Construction.RepairBasics
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.HolesAreComponents
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.FixedObstacle.Scales
import Mathlib.Tactic.Linarith

/-!
# Complete incidence of the holes (`p.records`, Section 13)

Distinct holes of an admissible hierarchy are disjoint and each lies in its screen
`B_{1.85 r_D}(x_D)`; hence a hole meeting `I(B)` is incident to `B` and lies in `I(B)`.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The region is monotone in the set. -/
theorem region_mono {D : Set (Hole d)} {A B : Set (PDE.Vec d)} (h : A ⊆ B) :
    region D A ⊆ region D B := by
  refine union_subset (h.trans subset_union_left) ?_
  refine iUnion₂_subset fun E hE => iUnion_subset fun hne => ?_
  refine subset_union_of_subset_right ?_ _
  exact subset_iUnion₂_of_subset E hE
    (subset_iUnion_of_subset (hne.mono (inter_subset_inter_right _ h)) Subset.rfl)

/-- A hole incident to `B` lies in `I(B)`. -/
theorem hole_subset_region {Hs : Set (Hole d)} {B : Set (PDE.Vec d)} {D : Hole d}
    (hD : D ∈ Hs) (hinc : (eBall D.rootCenter (1.85 * D.rootRadius) ∩ B).Nonempty) :
    D.carrier ⊆ region Hs B :=
  fun _ hx => Or.inr (mem_iUnion₂.mpr ⟨D, hD, mem_iUnion.mpr ⟨hinc, hx⟩⟩)

/-- **Complete incidence**, abstractly: for pairwise disjoint holes lying in their screens, a hole
meeting `I(B)` is incident to `B` and lies in `I(B)`. -/
theorem hole_incident_of_meets_region {Hs : Set (Hole d)}
    (hdisj : ∀ D ∈ Hs, ∀ D' ∈ Hs, (D.carrier ∩ D'.carrier).Nonempty → D = D')
    (hsub : ∀ D ∈ Hs, D.carrier ⊆ eBall D.rootCenter (1.85 * D.rootRadius))
    {B : Set (PDE.Vec d)} {D : Hole d} (hD : D ∈ Hs)
    (hmeet : (D.carrier ∩ region Hs B).Nonempty) :
    (eBall D.rootCenter (1.85 * D.rootRadius) ∩ B).Nonempty ∧ D.carrier ⊆ region Hs B := by
  obtain ⟨x, hxD, hxR⟩ := hmeet
  have hinc : (eBall D.rootCenter (1.85 * D.rootRadius) ∩ B).Nonempty := by
    rcases hxR with hxB | hxR
    · exact ⟨x, hsub D hD hxD, hxB⟩
    · obtain ⟨E, hE, hxR⟩ := mem_iUnion₂.mp hxR
      obtain ⟨hinc, hxE⟩ := mem_iUnion.mp hxR
      obtain rfl := hdisj D hD E hE ⟨x, hxD, hxE⟩
      exact hinc
  exact ⟨hinc, hole_subset_region hD hinc⟩

/-- The holes of an admissible hierarchy are pairwise disjoint and lie in their screens. -/
theorem holes_disjoint_screen (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      (∀ D ∈ holeSet H, ∀ D' ∈ holeSet H, (D.carrier ∩ D'.carrier).Nonempty → D = D') ∧
      ∀ D ∈ holeSet H, D.carrier ⊆ eBall D.rootCenter (1.85 * D.rootRadius) := by
  refine ForHierarchyScales.mono ((holes_are_components hd).and (hole_roots hd)) ?_
  intro K α S ⟨hcomp, hroots⟩ n H hH
  refine ⟨fun D hD D' hD' ⟨y, hy, hy'⟩ => ?_, fun D hD => ?_⟩
  · obtain ⟨⟨himg, hinj⟩, _⟩ := hcomp n H hH
    have h1 : D.carrier ∈ components (fixedObstacle 2.50 (holeList H)) := himg ▸ ⟨D, hD, rfl⟩
    have h2 : D'.carrier ∈ components (fixedObstacle 2.50 (holeList H)) := himg ▸ ⟨D', hD', rfl⟩
    exact hinj hD hD' ((component_eq_at h1 hy).symm.trans (component_eq_at h2 hy'))
  · obtain ⟨⟨β, hβ, _, hrad, _⟩, _, _, hsub⟩ := hroots n H hH D hD
    have hpos : 0 < D.rootRadius := by
      rw [hrad]
      exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
    refine hsub.trans (eBall_mono_radius _ ?_)
    linarith only [hpos]

end IsotropicDrift.Construction

end
