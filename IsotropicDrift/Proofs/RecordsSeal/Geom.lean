/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# Small geometric facts for the sealing block of `p.records` (Section 13)

A point within Euclidean distance `a` of a point of the cube `x + R□₀` lies in `x + (R + 2a)□₀`.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

open IsotropicDrift.Construction.UpdateRecords

variable {d : ℕ}

/-- Points near a cube lie in a larger concentric cube. -/
theorem recordsSeal_mem_cube_of_near {x y k : Vec d} {R a : ℝ} (hR : 0 < R)
    (hy : y ∈ cube x R) (h : vecEuclideanNorm (k - y) ≤ a) : k ∈ cube x (R + 2 * a) := by
  have ha : 0 ≤ a := (vecEuclideanNorm_nonneg _).trans h
  rw [mem_cube_iff_dist hR] at hy
  rw [mem_cube_iff_dist (by linarith only [hR, ha])]
  have := dist_triangle k y x
  linarith only [this, dist_le_euclidean k y, hy, h]

/-- The Euclidean distance of points of a ball of radius `u` is at most `2u`. -/
theorem recordsSeal_norm_le_of_mem {c x y : Vec d} {u : ℝ} (hx : x ∈ closedEBall c u)
    (hy : y ∈ closedEBall c u) : vecEuclideanNorm (x - y) ≤ 2 * u := by
  have h1 : vecEuclideanNorm (x - c) ≤ u := hx
  have h2 : vecEuclideanNorm (y - c) ≤ u := hy
  have := norm_sub_triangle x c y
  rw [vecEuclideanNorm_sub_comm c y] at this
  linarith only [this, h1, h2]

end IsotropicDrift.Construction.RecordsSeal

end
