/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBoundsA.Prefix

/-!
# `hdec` of Step 7: eventual lower bound on the depth constant
-/

public section

open Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `2 ≤ C_d` eventually (the depth constant is taken large). -/
theorem BAt.two_le_cDepth : BAt d fun _ E _ _ _ => 2 ≤ E.cDepth := by
  unfold BAt EventuallyDim EventuallyScales
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with cDep hcDep
  refine Eventually.of_forall fun _ => ?_
  intro K _ _ _ _ _ E _ _ hDep α hα _
  exact Eventually.of_forall fun m => Eventually.of_forall fun η S hS => hDep ▸ hcDep

end IsotropicDrift.Construction

end
