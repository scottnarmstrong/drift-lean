/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
import IsotropicDrift.Proofs.Holes.ClosureObstacle
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Symmetries

/-! # Fixed obstacles of reflected lists -/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`l.closure`, reflected obstacle** (Section 7). -/
theorem closure_obstacle (hd : 3 ≤ d) :
    ForClosureLists d fun _ _ _ _ y h HQ => ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cAttach d →
      ∀ L : Set (LBall d), IsRescaledList HQ A L → ∀ t : ℝ, 1.05 ≤ t → t ≤ 2.50 →
      fixedObstacle t (reflectedList y h L) =
        ⋃ ε : Fin d → SignType, reflectPoint y h ε '' fixedObstacle t L := by
  exact closure_obstacle_of_fixed_locality_and_covariance hd (fixed_obstacle_attached hd)
    (fixed_ball_reach hd) (fixed_decision_reach hd) (fixed_translate hd) (fixed_permute hd)

end IsotropicDrift.Construction
