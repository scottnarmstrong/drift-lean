/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.Label

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The label `β` moved by `v`. -/
def Label.translate (v : PDE.Vec d) (β : Label d) : Label d :=
  ⟨β.center + v, β.radius, β.generation⟩

end IsotropicDrift

end
