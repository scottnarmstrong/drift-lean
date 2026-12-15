/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The open cube `x + R □₀ = x + (-R/2, R/2)^d` (Section 6, Conventions). -/
def cube (x : PDE.Vec d) (R : ℝ) : Set (PDE.Vec d) :=
  Set.pi Set.univ fun i => Set.Ioo (x i - R / 2) (x i + R / 2)

end IsotropicDrift

end
