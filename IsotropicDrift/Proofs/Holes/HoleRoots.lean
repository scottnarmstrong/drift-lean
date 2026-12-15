/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
import IsotropicDrift.Proofs.Holes.ObstacleComponents
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion

/-! # Root balls of holes -/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`d.bigobstacle`, roots of the holes** (Section 7). -/
theorem hole_roots (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
      (∃ β ∈ H, D.rootCenter = β.center ∧ D.rootRadius = 3 * (cRad d * β.radius) ∧
        HasRootGeneration (obstacleBalls 2.50 (holeList H)) D β.generation) ∧
      D.rootRadius ≤ S.r n ∧ eBall D.rootCenter D.rootRadius ⊆ D.carrier ∧
        D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) := by
  exact hole_roots_of_fixed_obstacle_attached hd (fixed_obstacle_attached hd)

end IsotropicDrift.Construction
