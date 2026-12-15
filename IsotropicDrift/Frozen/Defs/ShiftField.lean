/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.LatticePoint

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- Translation `f(· + z)` of a field by `z ∈ ℤ^d`. -/
def shiftField {E : Type*} (z : Fin d → ℤ) (f : PDE.Vec d → E) : PDE.Vec d → E :=
  fun x => f (x + latticePoint z)

end IsotropicDrift

end
