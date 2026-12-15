/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.DimensionalConstants

@[expose] public section

namespace IsotropicDrift.DimensionalConstants

variable {d : ℕ}
variable (K : DimensionalConstants d)

/-- `τ = min{1/16, (α-1)/16, γ_A/4}` (`e.tau`, `e.ind.exponents`). -/
noncomputable def tau (α : ℝ) : ℝ := min (1 / 16) (min ((α - 1) / 16) (K.gammaA / 4))

end IsotropicDrift.DimensionalConstants

end
