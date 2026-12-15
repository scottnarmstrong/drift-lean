/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsCSharp
public import IsotropicDrift.Frozen.Defs.ScaleParameters
public import IsotropicDrift.Frozen.Defs.ScaleParametersM

@[expose] public section

namespace IsotropicDrift.ScaleParameters

variable {d : ℕ}
variable {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

/-- The cap `N_j = ⌈c_♯ m_{j+1}⌉` (`e.scales`). -/
noncomputable def capN (j : ℕ) : ℕ := ⌈K.cSharp α * (S.m (j + 1) : ℝ)⌉₊

end IsotropicDrift.ScaleParameters

end
