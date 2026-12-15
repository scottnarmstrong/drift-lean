/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Defs
public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Foundations.PatchCore.CutoffGeometry
import IsotropicDrift.Foundations.PatchCore.CutoffSupport
import IsotropicDrift.Foundations.PatchCore.Enlargements
import IsotropicDrift.Foundations.PatchCore.HoleGeometry
import IsotropicDrift.Foundations.PatchCore.LiftGeometry
import IsotropicDrift.Foundations.PatchCore.ObstacleBoundary
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Foundations.PatchCore.WeightGeometry
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.HolesAreComponents
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The geometry of one hole used by the compact correction

All geometric facts of the paragraph *Geometry* of the proof of `l.patch` (Section 11),
derived from the hierarchy for the hole `D`, collected as one record for the later files.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE PatchCore

variable {d : ℕ}

/-- The geometric facts of Section 11 at the hole `D` and the triple `tr`. Every field is
derived from the admissible hierarchy in `patch_geom`. -/
structure PatchGeom (κ : KitConstants d) (p : ConstructionParams d) (n : ℕ)
    (H : Set (Label d)) (tr : ℕ) (D : Hole d) : Prop where
  standing : κ.Standing p
  mem : D ∈ holes p H
  radius_pos : ∀ D' ∈ holes p H, 0 < D'.rootRadius
  isOpen_hole : ∀ D' ∈ holes p H, IsOpen D'.carrier
  ball_subset : ∀ D' ∈ holes p H, eBall D'.rootCenter D'.rootRadius ⊆ D'.carrier
  subset_ball : ∀ D' ∈ holes p H,
    D'.carrier ⊆ eBall D'.rootCenter (1.01 * D'.rootRadius)
  union_eq : ballsSet (holeBalls p H) = ⋃ D' ∈ holes p H, D'.carrier
  finite : (patchI p H D).Finite
  neighbor_ball : ∀ D' ∈ patchI p H D,
    eBall D'.rootCenter (1.7 * D'.rootRadius) ⊆ eBall D.rootCenter (1.41 * D.rootRadius)
  gen_lt : ∀ D' ∈ patchI p H D, holeGen p H D' < holeGen p H D
  support : ∀ D' ∈ holes p H,
    tsupport (holeCutoff p H D') ⊆ eBall D'.rootCenter (1.39 * D'.rootRadius)
  eq_one : ∀ D' ∈ holes p H, EqOn (holeCutoff p H D') (fun _ => 1) D'.carrier
  const : ∀ D' ∈ holes p H, ∀ D'' ∈ holes p H,
    ∃ b : ℝ, EqOn (holeCutoff p H D') (fun _ => b) D''.carrier
  zero_on : ∀ D' ∈ holes p H, ∀ D'' ∈ holes p H, D'' ≠ D' →
    holeGen p H D' ≤ holeGen p H D'' → EqOn (holeCutoff p H D') (fun _ => 0) D''.carrier
  const_lower : ∀ D' ∈ holes p H, ∀ D'' : Hole d, holeGen p H D' < holeGen p H D'' →
    EqOn (holeCutoff p H D'') (fun _ => holeCutoff p H D'' D'.rootCenter)
      (tsupport (holeCutoff p H D'))
  disjoint : ∀ i ∈ patchI p H D, ∀ j ∈ patchI p H D, i ≠ j → holeGen p H i = holeGen p H j →
    Disjoint (tsupport (holeCutoff p H i)) (tsupport (holeCutoff p H j))
  fixed : IsFixedObstacleBalls p n (holeBalls p H)
  clear : ∀ D' ∈ holes p H,
    ClearHyp p n (holeBalls p H) D'.rootCenter D'.rootRadius (holeGen p H D')
  boundary : ∀ᵐ x ∂(volume : Measure (Vec d)),
    x ∈ obstacleSet (holeBalls p H) → x ∈ ballsSet (holeBalls p H)
  pairs : IsIncreasingPairBalls p n
    (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩)
    (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)
  outer : ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩) ⊆
    ⋃ D' ∈ holes p H, D'.carrier

private theorem ballsSet_retainedLabels (t : ℝ) (L : Set (LBall d)) :
    ballsSet (retainedLabels t L) = fixedObstacle t L := by
  unfold ballsSet retainedLabels fixedObstacle ballsUnion
  ext x
  simp only [mem_iUnion, exists_prop, mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
    exact ⟨B, hB, hx⟩
  · rintro ⟨B, hB, hx⟩
    exact ⟨B.toLabel, ⟨B, hB, rfl⟩, hx⟩

/-- The facts of Section 11 hold for every hole of every admissible hierarchy, for all
sufficiently small constants and large scales. -/
theorem patch_geom (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (H : Set (Label d)),
        IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
        PatchGeom κ ⟨K, E, α, S, η, Lam⟩ n H tr D := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (holes_are_components hd)
      (ForHierarchyScales.and (holeCutoff_tsupport_subset hd)
        (ForHierarchyScales.and (holeCutoff_eqOn_holes hd)
          (ForHierarchyScales.and (holeCutoff_eqOn_tsupport_lower hd)
            (ForHierarchyScales.and (hole_gen_lt_and_radius_le_of_meets_patch_ball hd)
              (ForHierarchyScales.and (neighbor_ball_subset_of_meets_patch_ball hd)
                (ForHierarchyScales.and (patch_neighbors_finite hd)
                  (ForHierarchyScales.and (patch_same_generation_disjoint_support hd)
                    (ForHierarchyScales.and (patch_clearHyp hd)
                      (ForHierarchyScales.and (patch_fixedObstacle_ae_open hd)
                        (ForHierarchyScales.and (patch_enlargement_pairs hd)
                          (patch_standing hd κ)))))))))))))
  intro K α S ⟨hRoots, hComp, hSupp, hCut, hLow, hNear, hNb, hFin, hDis, hClear, hBd, hPair,
    hStand⟩ E η Lam n H hH D hD tr htr
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hR (i : Hole d) (hi : i ∈ holeSet H) : 0 < i.rootRadius := by
    obtain ⟨⟨β, hβ, _, hr, _⟩, _⟩ := hRoots n H hH i hi
    rw [hr]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  have hopen (i : Hole d) (hi : i ∈ holeSet H) : IsOpen i.carrier := by
    obtain ⟨z, _, he⟩ := hi.1
    rw [← he]
    apply IsOpen.connectedComponentIn
    exact isOpen_iUnion fun Q => isOpen_iUnion fun _ => eBall_isOpen Q.center Q.radius
  have hUnion : ballsSet (holeBalls p H) = ⋃ D' ∈ holes p H, D'.carrier := by
    change ballsSet (retainedLabels 2.50 (holeList H)) = _
    rw [ballsSet_retainedLabels]
    apply Subset.antisymm
    · intro x hx
      have hc : connectedComponentIn (fixedObstacle 2.50 (holeList H)) x ∈
          components (fixedObstacle 2.50 (holeList H)) := mem_image_of_mem _ hx
      rw [← (hComp n H hH).1.1] at hc
      obtain ⟨D', hD', he⟩ := hc
      exact mem_iUnion₂.mpr ⟨D', hD', he ▸ mem_connectedComponentIn hx⟩
    · exact iUnion₂_subset fun D' hD' => component_subset hD'.1
  have hD' : D ∈ holeSet H := hD
  refine
    { standing := hStand E η Lam
      mem := hD
      radius_pos := hR
      isOpen_hole := hopen
      ball_subset := fun i hi => (hRoots n H hH i hi).2.2.1
      subset_ball := fun i hi => (hRoots n H hH i hi).2.2.2
      union_eq := hUnion
      finite := hFin n H hH D hD
      neighbor_ball := fun i hi => (hNb n H hH D hD i hi.1 hi.2.1 hi.2.2).2
      gen_lt := fun i hi => ?_
      support := fun i hi => hSupp E η Lam n H hH i hi
      eq_one := fun i hi => (hCut E η Lam n H hH i hi).1
      const := fun i hi j hj => ?_
      zero_on := fun i hi j hj hne hle => ((hCut E η Lam n H hH i hi).2 j hj hne).2 hle
      const_lower := fun i hi j hg => hLow E η Lam n H hH i hi j hg
      disjoint := fun i hi j hj hne hg => hDis E η Lam n H hH j hj.1 i hi.1 hne hg |>.symm
      fixed := (hClear E η Lam n H hH D hD).1
      clear := fun i hi => (hClear E η Lam n H hH i hi).2.1
      boundary := hBd E η Lam n _ (hClear E η Lam n H hH D hD).1
      pairs := (hPair E η Lam n H hH D hD tr htr).2.1
      outer := (hPair E η Lam n H hH D hD tr htr).2.2.2.2 }
  · have hsub : eBall D.rootCenter (1.4 * D.rootRadius) ⊆
        eBall D.rootCenter (2.2 * D.rootRadius) := fun x hx =>
      lt_of_lt_of_le (show vecEuclideanNorm (x - D.rootCenter) < _ from hx)
        (mul_le_mul_of_nonneg_right (by norm_num : (1.4 : ℝ) ≤ 2.2) (hR D hD').le)
    obtain ⟨x, hxi, hx⟩ := hi.2.2
    exact (hNear n H hH D hD i hi.1 hi.2.1 ⟨x, hxi, hsub hx⟩).1
  · by_cases h : j = i
    · subst h
      exact ⟨1, (hCut E η Lam n H hH j hj).1⟩
    · exact ⟨_, ((hCut E η Lam n H hH i hi).2 j hj h).1⟩

end IsotropicDrift.Foundations.PatchA
