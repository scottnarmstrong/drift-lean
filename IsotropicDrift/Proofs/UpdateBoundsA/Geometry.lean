/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HolesAreComponents
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.PatchCore.HoleGeometry

/-!
# Holes of one generation (Section 11)

"At most one multiplier per generation acts at each point": the balls `B_{1.8 r_D}(x_D)` of the
holes of one generation are pairwise disjoint (separation of the labels, `d.hierarchy`(i)), and
the set of holes is countable (local finiteness of `ℋ`), so that almost-everywhere statements about
every hole hold simultaneously.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The labels of a hierarchy are countable (`IsHierarchy` is locally finite). -/
theorem hierarchy_countable {n : ℕ} {H : Set (Label d)} (hH : IsHierarchy n H) : H.Countable := by
  have : H ⊆ ⋃ N : ℕ, {β ∈ H | β.center ∈ Metric.ball (0 : PDE.Vec d) N} := by
    intro β hβ
    obtain ⟨N, hN⟩ := exists_nat_gt (dist β.center 0)
    exact mem_iUnion.mpr ⟨N, hβ, Metric.mem_ball.mpr hN⟩
  exact Set.Countable.mono this (Set.countable_iUnion fun N =>
    (hH.2 _ Metric.isBounded_ball).countable)

/-- A hole is determined by its root ball. -/
theorem hole_eq_of_root_eq (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H, ∀ D' ∈ holeSet H,
        D.rootCenter = D'.rootCenter → D.rootRadius = D'.rootRadius → D = D' := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd) (holes_are_components hd))
  rintro K α S ⟨hroots, hcomp⟩ n H hH D hD D' hD' hc hr
  have hcomp := hcomp n H hH
  obtain ⟨⟨β, hβ, hβc, hβr, -⟩, -, hball, -⟩ := hroots n H hH D hD
  obtain ⟨-, -, hball', -⟩ := hroots n H hH D' hD'
  have hrpos : 0 < D.rootRadius := by
    rw [hβr]; exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  have hy : D.rootCenter ∈ eBall D.rootCenter D.rootRadius := by
    change PDE.vecEuclideanNorm (D.rootCenter - D.rootCenter) < D.rootRadius
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]; exact hrpos
  have hy' : D.rootCenter ∈ eBall D'.rootCenter D'.rootRadius := by rw [← hc, ← hr]; exact hy
  have hDc : D.carrier ∈ components (fixedObstacle 2.50 (holeList H)) := by rw [← hcomp.1.1]; exact ⟨D, hD, rfl⟩
  have hDc' : D'.carrier ∈ components (fixedObstacle 2.50 (holeList H)) := by rw [← hcomp.1.1]; exact ⟨D', hD', rfl⟩
  obtain ⟨x, -, hxD⟩ := hDc
  obtain ⟨x', -, hxD'⟩ := hDc'
  have h1 := connectedComponentIn_eq (hxD ▸ hball hy)
  have h2 := connectedComponentIn_eq (hxD' ▸ hball' hy')
  refine hcomp.1.2 hD hD' ?_
  rw [← hxD, ← hxD', h1, h2]

/-- The holes of an admissible hierarchy are countable. -/
theorem updateBoundsA_holes_countable (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → (holeSet H).Countable := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd) (hole_eq_of_root_eq hd))
  rintro K α S ⟨hroots, heq⟩ n H hH
  have hmaps : Set.MapsTo (fun D : Hole d => (D.rootCenter, D.rootRadius)) (holeSet H)
      ((fun β : Label d => (β.center, 3 * (cRad d * β.radius))) '' H) := by
    intro D hD
    obtain ⟨⟨β, hβ, hc, hr, -⟩, -⟩ := hroots n H hH D hD
    exact ⟨β, hβ, Prod.ext hc.symm hr.symm⟩
  refine hmaps.countable_of_injOn ?_ ((hierarchy_countable hH.1).image _)
  intro D hD D' hD' h
  exact heq n H hH D hD D' hD' (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- **At most one multiplier per generation acts at each point** (Section 11): the balls
`B_{1.8 r_D}(x_D)` of two different holes of the same root generation are disjoint. -/
theorem holes_same_gen_balls_disjoint (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H, ∀ D' ∈ holeSet H, D ≠ D' →
        holeRootGen H D = holeRootGen H D' →
        Disjoint (eBall D.rootCenter (1.8 * D.rootRadius))
          (eBall D'.rootCenter (1.8 * D'.rootRadius)) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (hole_eq_of_root_eq hd) (holeGen_spec hd)))
  rintro K α S ⟨hroots, heq, hgen⟩ n H hH D hD D' hD' hne hg
  obtain ⟨⟨β, hβ, hc, hr, hβg⟩, -⟩ := hroots n H hH D hD
  obtain ⟨⟨β', hβ', hc', hr', hβg'⟩, -⟩ := hroots n H hH D' hD'
  have e1 := ((hgen n H hH D hD).2 _ hβg)
  have e2 := ((hgen n H hH D' hD').2 _ hβg')
  have hbb : β ≠ β' := by
    rintro rfl
    exact hne (heq n H hH D hD D' hD' (hc.trans hc'.symm) (hr.trans hr'.symm))
  have hsep := hH.2.1 β hβ β' hβ' hbb (e1.trans (hg.trans e2.symm))
  have hp := (hH.1.1 β hβ).1
  have hp' := (hH.1.1 β' hβ').1
  have h24 := K.rSep_ge
  have hcr := cRad_pos d
  rw [Set.disjoint_left]
  intro z hz hz'
  change PDE.vecEuclideanNorm (z - D.rootCenter) < 1.8 * D.rootRadius at hz
  change PDE.vecEuclideanNorm (z - D'.rootCenter) < 1.8 * D'.rootRadius at hz'
  have htri := euclidean_dist_triangle β.center z β'.center
  rw [PDE.vecEuclideanNorm_sub_comm β.center z] at htri
  rw [hc, hr] at hz
  rw [hc', hr'] at hz'
  have hpos : 0 < cRad d * (β.radius + β'.radius) := mul_pos hcr (add_pos hp hp')
  have hprod := mul_nonneg (sub_nonneg.mpr h24) (add_pos hp hp').le
  nlinarith only [hsep, htri, hz, hz', hpos, hprod]

/-- A hole of root generation at least that of `D` misses `B_{2.2 r_D}(x_D)` (Section 11:
`B_{1.8 r_{D''}}(x_{D''})` misses the holes treated before `D''`). -/
theorem hole_earlier_misses_ball (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H, ∀ D' ∈ holeSet H, D' ≠ D →
        holeRootGen H D ≤ holeRootGen H D' →
        Disjoint D'.carrier (eBall D.rootCenter (2.2 * D.rootRadius)) := by
  apply ForHierarchyScales.mono (Foundations.PatchCore.hole_gen_lt_and_radius_le_of_meets_patch_ball hd)
  intro K α S h n H hH D hD D' hD' hne hle
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hm
  exact absurd (h n H hH D hD D' hD' hne hm).1 (not_lt.mpr hle)

end IsotropicDrift.Construction

end
