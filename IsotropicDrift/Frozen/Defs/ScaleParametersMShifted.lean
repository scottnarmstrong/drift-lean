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
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParameters

@[expose] public section

namespace IsotropicDrift.ScaleParameters

variable {d : ℕ}
variable {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

/-- The exponents `m_{j-2}`, `j ∈ ℕ`: `m_{-2}` is the base exponent and
`m_{n+1} = ⌈(1 + τ/2) m_n⌉` (`e.scales`). -/
noncomputable def mShifted : ℕ → ℕ
  | 0 => S.mBase
  | j + 1 => ⌈(1 + K.tau α / 2) * (mShifted j : ℝ)⌉₊

end IsotropicDrift.ScaleParameters

end
