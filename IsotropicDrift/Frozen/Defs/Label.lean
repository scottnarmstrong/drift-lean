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

/-- A label `β = (x_β, r̃_β, k_β)`: center, nominal radius and generation. -/
structure Label (d : ℕ) where
  center : PDE.Vec d
  radius : ℝ
  generation : ℕ

end IsotropicDrift

end
