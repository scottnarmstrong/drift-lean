/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The gauged coefficient `a_{ρ,h} = ρ a - h` (`e.gauge.def`). -/
def gaugedCoeff (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (h : PDE.Vec d → PDE.Mat d) :
    PDE.Vec d → PDE.Mat d :=
  fun x => ρ x • a x - h x

end IsotropicDrift

end
