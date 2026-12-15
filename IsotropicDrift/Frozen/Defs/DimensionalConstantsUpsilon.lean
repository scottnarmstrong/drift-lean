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
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsCSharp

@[expose] public section

namespace IsotropicDrift.DimensionalConstants

variable {d : ℕ}
variable (K : DimensionalConstants d)

/-- The moment order `Υ = max{⌈4·10⁵ d/δ⌉, ⌈10⁵·65^d/(δ₁ c_♯)⌉}` (`e.params.other`). -/
noncomputable def upsilon (α : ℝ) : ℕ :=
  max ⌈4 * 10 ^ 5 * (d : ℝ) / K.delta α⌉₊ ⌈10 ^ 5 * (65 : ℝ) ^ d / (K.delta1 α * K.cSharp α)⌉₊

end IsotropicDrift.DimensionalConstants

end
