/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
import IsotropicDrift.Proofs.Holes.ObstacleComponents
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion
import IsotropicDrift.Proofs.FixedObstacle.Containment

/-! # Containment of old-obstacle components in holes -/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`d.bigobstacle`, components of the old obstacle** (Section 7). -/
theorem old_component_in_hole (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ E ∈ oldComponents H,
      (∃! D : Hole d, D ∈ holeSet H ∧ E.carrier ⊆ D.carrier) ∧
      (∃ β ∈ H, E.rootCenter = β.center ∧ E.rootRadius = 2.50 * β.radius) ∧
      ∀ D ∈ holeSet H, E.carrier ⊆ D.carrier →
        closedEBall E.rootCenter (1.7 * E.rootRadius) ⊆ D.carrier ∧
          D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) := by
  exact old_component_in_hole_of_fixed_obstacle_attached_and_fixed_sandwich hd
    (fixed_obstacle_attached hd) (fixed_sandwich hd)

end IsotropicDrift.Construction
