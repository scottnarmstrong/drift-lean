/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Frozen.Defs.ScaleParameters
public import IsotropicDrift.Frozen.Defs.ScaleParametersM

@[expose] public section

namespace IsotropicDrift.ScaleParameters

variable {d : ℕ}
variable {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

/-- The stage scale `r_n = 3^{m_n}` (`e.scales`). -/
noncomputable def r (n : ℕ) : ℝ := (3 : ℝ) ^ S.m n

end IsotropicDrift.ScaleParameters

end
