/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.Vec2

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The vector `X = (X₁, X₂) ∈ ℝ^{2d}`. -/
def vec2 (X₁ X₂ : PDE.Vec d) : Vec2 d := Sum.elim X₁ X₂

end IsotropicDrift

end
