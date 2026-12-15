/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle

/-! # The fixed obstacle in labels and in retained balls -/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The label and retained-ball descriptions give the same closed obstacle. -/
theorem obstacleSet_retainedLabels (t : ℝ) (L : Set (LBall d)) :
    obstacleSet (retainedLabels t L) = closure (fixedObstacle t L) := by
  unfold obstacleSet
  congr 1
  unfold ballsSet retainedLabels fixedObstacle ballsUnion
  exact Set.biUnion_image

end IsotropicDrift.Construction

end
