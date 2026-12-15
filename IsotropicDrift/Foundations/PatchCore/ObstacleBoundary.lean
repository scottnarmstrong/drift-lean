/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Null boundary of the patch obstacle

The passage from the open holes to their closure in Section 11
uses that their locally finite spherical walls have measure zero.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

private theorem patch_closure_difference_null {ι : Type*}
    (b : ι → Vec d) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hloc : LocallyFinite (fun i => eBall (b i) (r i))) :
    volume (closure (⋃ i, eBall (b i) (r i)) \ ⋃ i, eBall (b i) (r i)) = 0 := by
  let : Countable ι := countable_univ_iff.mp
    (hloc.countable_univ fun i => ⟨b i, eBall_center_mem (hr i)⟩)
  rw [hloc.closure_iUnion]
  refine measure_mono_null (t := ⋃ i, frontier (eBall (b i) (r i))) ?_
    (measure_iUnion_null fun i => ?_)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [(eBall_isOpen _ _).frontier_eq]
    exact ⟨hi, fun h => hx' (mem_iUnion.mpr ⟨i, h⟩)⟩
  · have he : eBall (b i) (r i) = euclideanBall (b i) (r i) :=
      Set.ext fun _ => (mem_euclideanBall_iff_vecEuclideanNorm_lt (hr i)).symm
    rw [he]
    exact (convex_euclideanBall _ _).addHaar_frontier volume

/-- Almost every point of the closed fixed obstacle of Section 11
is in its open ball union. -/
theorem patch_fixedObstacle_ae_open (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (Bs : Set (Label d)),
        let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
        IsFixedObstacleBalls p n Bs →
          ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ obstacleSet Bs → x ∈ ballsSet Bs := by
  apply ForHierarchyScales.mono (fixed_obstacle_attached hd)
  intro K α S hfix E η Lam n Bs p hBs
  obtain ⟨H, hH, A, t, L, hA, hOne, hL, ht, ht', rfl⟩ := hBs
  let T := obstacleBalls t L
  have hi := (hfix n H hH A hOne hA L hL t ht ht').2.2.1.1.1
  have hloc : LocallyFinite (fun B : T => eBall B.val.center B.val.radius) :=
    locallyFinite_retained_of_injOn hd hH hL hA ht ht' (Bs := T) subset_rfl hi
  have hU : ballsSet (retainedLabels t L) = ⋃ B : T, eBall B.val.center B.val.radius := by
    ext x
    simp only [ballsSet, retainedLabels, mem_iUnion, exists_prop, mem_image]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
      exact ⟨⟨B, hB⟩, hx⟩
    · rintro ⟨B, hx⟩
      exact ⟨B.val.toLabel, ⟨B.val, B.property, rfl⟩, hx⟩
  apply ae_iff.mpr
  simp only [not_imp, ← mem_sdiff, ofPred_mem_eq, obstacleSet, hU]
  exact patch_closure_difference_null _ _
    (fun B : T => retained_member_pos hd hH hL ht ht' B.property) hloc

end IsotropicDrift.Foundations.PatchCore
