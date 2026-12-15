/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Frozen.Defs.NSub
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau

@[expose] public section

namespace IsotropicDrift.DimensionalConstants

variable {d : ℕ}
variable (K : DimensionalConstants d)

/-- `δ₁ = τ / (200 n_sub)` (`e.tau`). -/
noncomputable def delta1 (α : ℝ) : ℝ := K.tau α / (200 * nSub d)

end IsotropicDrift.DimensionalConstants

end
