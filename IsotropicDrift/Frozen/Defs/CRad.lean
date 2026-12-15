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

/-- The radius constant `C_rad = 2(12^d + 3)` (Section 7, `e.Crad`). -/
def cRad (d : ℕ) : ℝ := 2 * (12 ^ d + 3)

end IsotropicDrift

end
