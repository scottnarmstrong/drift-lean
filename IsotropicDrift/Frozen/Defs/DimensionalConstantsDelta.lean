/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1

@[expose] public section

namespace IsotropicDrift.DimensionalConstants

variable {d : ℕ}
variable (K : DimensionalConstants d)

/-- `δ = τ δ₁ / 16` (`e.params.other`). -/
noncomputable def delta (α : ℝ) : ℝ := K.tau α * K.delta1 α / 16

end IsotropicDrift.DimensionalConstants

end
