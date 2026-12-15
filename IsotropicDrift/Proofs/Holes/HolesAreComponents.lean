/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
import IsotropicDrift.Proofs.Holes.ObstacleComponents
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion

/-! # Carriers of the fixed-obstacle components -/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (Section 7) The carriers of the holes are exactly the components of the fixed
obstacle, and a hole is determined by its carrier; likewise for the old obstacle. -/
theorem holes_are_components (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      (Hole.carrier '' holeSet H = components (fixedObstacle 2.50 (holeList H)) ∧
        Set.InjOn Hole.carrier (holeSet H)) ∧
      Hole.carrier '' oldComponents H = components (oldObstacleSet H) ∧
        Set.InjOn Hole.carrier (oldComponents H) := by
  exact holes_are_components_of_fixed_obstacle_attached hd (fixed_obstacle_attached hd)

end IsotropicDrift.Construction
