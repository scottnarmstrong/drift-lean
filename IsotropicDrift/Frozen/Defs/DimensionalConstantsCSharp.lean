/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau

@[expose] public section

namespace IsotropicDrift.DimensionalConstants

variable {d : ℕ}
variable (K : DimensionalConstants d)

/-- `c_♯ = 10⁻⁴ τ / (3^d log₃(30(2 C_shell + 4 R_sep + 4)))` (`e.params.other`). -/
noncomputable def cSharp (α : ℝ) : ℝ :=
  K.tau α / 10 ^ 4 /
    ((3 : ℝ) ^ d * Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)))

end IsotropicDrift.DimensionalConstants

end
