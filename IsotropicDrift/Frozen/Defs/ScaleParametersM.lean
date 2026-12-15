/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Frozen.Defs.ScaleParameters
public import IsotropicDrift.Frozen.Defs.ScaleParametersMShifted

@[expose] public section

namespace IsotropicDrift.ScaleParameters

variable {d : ℕ}
variable {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

/-- The stage exponent `m_n`, `n ∈ ℕ₀`. -/
noncomputable def m (n : ℕ) : ℕ := S.mShifted (n + 2)

end IsotropicDrift.ScaleParameters

end
