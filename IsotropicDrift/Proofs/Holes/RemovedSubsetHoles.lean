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

/-! # Containment of the removed set given the enlargement inclusions -/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Conditional on `enlargement_inclusions` (unproved):
**`d.bigobstacle`, the removed set** (Section 7): `𝒰_n ⊆ B_{1.51}[ℋ] ⊆ ⋃𝒟(ℋ)`. -/
theorem removed_subset_holes_of_enlargement_inclusions (hd : 3 ≤ d)
    (hInclusions : ForEnlargement d fun _ _ _ n H =>
      wSet n H 4 ⊆ ballUnion 1.51 (upTo H n) ∧
        ballUnion 1.10 (upTo H (n + 1) \ upTo H n) ⊆ wSet n H 6 ∧
        ballUnion 1.50 (upTo H (n + 1)) ⊆ wSet n H 7 ∧
        wSet n H 7 ⊆ ballUnion 1.51 (upTo H (n + 1))):
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      ballsUnion (removedBalls H n) ⊆ ballUnion 1.51 H ∧
        ballUnion 1.51 H ⊆ ⋃ D ∈ holeSet H, D.carrier := by
  exact removed_subset_holes_of_fixed_obstacle_attached_fixed_sandwich_enlargement_inclusions hd
    (fixed_obstacle_attached hd) (fixed_sandwich hd) hInclusions

end IsotropicDrift.Construction
