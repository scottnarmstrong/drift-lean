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

/-! # Nesting of the old obstacle and holes -/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`d.bigobstacle`, nesting** (Section 7): `B_{2.50}[ℋ] ⊆ 𝒦(ℋ) ⊆ B_{2.6}[ℋ] ⊆ ⋃𝒟(ℋ)`. -/
theorem obstacle_nesting (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      ballUnion 2.50 H ⊆ oldObstacleSet H ∧ oldObstacleSet H ⊆ ballUnion 2.6 H ∧
        ballUnion 2.6 H ⊆ ⋃ D ∈ holeSet H, D.carrier := by
  exact obstacle_nesting_of_fixed_obstacle_attached_and_fixed_sandwich hd
    (fixed_obstacle_attached hd) (fixed_sandwich hd)

end IsotropicDrift.Construction
