/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import IsotropicDrift.Frozen.Defs.Cube

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The triadic cube `□_m = (-3^m/2, 3^m/2)^d` (Section 1). -/
def triadicCube (d : ℕ) (m : ℕ) : Set (PDE.Vec d) :=
  cube 0 ((3 : ℝ) ^ m)

end IsotropicDrift

end
