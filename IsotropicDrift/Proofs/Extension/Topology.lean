/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
import IsotropicDrift.Proofs.FixedObstacle.Roots
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Closed retained balls and the null frontier of a fixed obstacle -/

public section

open MeasureTheory PDE Set

namespace IsotropicDrift.Construction

variable {d n : ℕ} {p : ConstructionParams d} {Bs : Set (Label d)}

theorem fixed_obstacle_locallyFinite (hd : 3 ≤ d)
    (hBs : IsFixedObstacleBalls p n Bs)
    (hsep : 100 * (cRad d * cAttach d) ≤ p.K.rSep)
    (hm : 100 ≤ p.K.tau p.α * p.S.mBase)
    (hg : 0 < gHole p.S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1) :
    LocallyFinite (fun β : Bs => eBall β.val.center β.val.radius) ∧
      ∀ β ∈ Bs, 0 < β.radius := by
  obtain ⟨H, hH, A, t, L, hA, _, hL, ht, ht', rfl⟩ := hBs
  let J := obstacleBalls t L
  let f : J → retainedLabels t L := fun B => ⟨B.val.toLabel, ⟨B.val, B.property, rfl⟩⟩
  have hinj : Set.InjOn LBall.label J :=
    (fixed_local_attachment_data hd hH hL hA ht ht' hsep hm hg hgs).2.2.1.1
  constructor
  · apply LocallyFinite.of_comp_surjective (g := f)
    · rintro ⟨_, ⟨B, hB, rfl⟩⟩
      exact ⟨⟨B, hB⟩, rfl⟩
    · exact locallyFinite_retained_of_injOn hd hH hL hA ht ht' Subset.rfl hinj
  · rintro _ ⟨B, hB, rfl⟩
    exact retained_member_pos hd hH hL ht ht' hB

private theorem ballsSet_eq_iUnion (Bs : Set (Label d)) :
    ballsSet Bs = ⋃ β : Bs, eBall β.val.center β.val.radius := by
  rw [ballsSet, iUnion_subtype]

/-- Local finiteness gives closed-ball coverage of the full obstacle. -/
theorem fixed_obstacle_mem_closure_ball
    (hloc : LocallyFinite (fun β : Bs => eBall β.val.center β.val.radius))
    {x : Vec d} (hx : x ∈ obstacleSet Bs) :
    ∃ β ∈ Bs, x ∈ closure (eBall β.center β.radius) := by
  rw [obstacleSet, ballsSet_eq_iUnion, hloc.closure_iUnion] at hx
  obtain ⟨β, hβ⟩ := mem_iUnion.mp hx
  exact ⟨β.val, β.property, hβ⟩

/-- Every frontier point lies on a retained sphere, and the spheres form a
countable family. -/
theorem fixed_obstacle_volume_frontier
    (hloc : LocallyFinite (fun β : Bs => eBall β.val.center β.val.radius))
    (hpos : ∀ β ∈ Bs, 0 < β.radius) :
    volume (frontier (obstacleSet Bs)) = 0 := by
  have hne (β : Bs) : (eBall β.val.center β.val.radius).Nonempty := by
    refine ⟨β.val.center, ?_⟩
    change vecEuclideanNorm (β.val.center - β.val.center) < β.val.radius
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hpos β.val β.property
  let : Countable Bs := countable_univ_iff.mp (hloc.countable_univ hne)
  have hnull (β : Bs) : volume (frontier (eBall β.val.center β.val.radius)) = 0 := by
    rw [GoodLambda.eBall_eq_roundBall _ (hpos β.val β.property)]
    exact (convex_euclideanBall _ _).addHaar_frontier volume
  apply measure_mono_null _ (measure_iUnion_null hnull)
  intro x hx
  obtain ⟨β, hβ, hb⟩ := fixed_obstacle_mem_closure_ball hloc
    (by simpa only [obstacleSet, closure_closure] using frontier_subset_closure hx)
  apply mem_iUnion.mpr
  refine ⟨⟨β, hβ⟩, hb, fun hi => hx.2 (interior_mono ?_ hi)⟩
  exact fun y hy => subset_closure (mem_iUnion₂.mpr ⟨β, hβ, hy⟩ : y ∈ ballsSet Bs)

end IsotropicDrift.Construction

end
