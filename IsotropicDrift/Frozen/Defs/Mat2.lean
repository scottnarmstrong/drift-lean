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

/-- The space of `2d × 2d` real matrices, in the block indexing of `Vec2`. -/
abbrev Mat2 (d : ℕ) := Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ

end IsotropicDrift

end
