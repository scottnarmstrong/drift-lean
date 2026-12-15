/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Frozen.Defs.Label

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- `B_θ[ℋ] = ⋃_{β∈ℋ} B_{θ r̃_β}(x_β)`. -/
def ballUnion (θ : ℝ) (H : Set (Label d)) : Set (PDE.Vec d) :=
  ⋃ β ∈ H, eBall β.center (θ * β.radius)

end IsotropicDrift

end
