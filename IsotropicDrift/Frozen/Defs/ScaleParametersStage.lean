/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import PDEFoundation.Ambient.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParameters
public import IsotropicDrift.Frozen.Defs.ScaleParametersM

@[expose] public section

namespace IsotropicDrift.ScaleParameters

variable {d : ℕ}
variable {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

/-- The stage of a scale, `n(m) = max{n ∈ ℕ₀ : m_n ≤ (1 - τ/4) m}`, and `n(m) = 0` if the set is
empty (`e.ind.stage`, Section 3). The set is finite because `m_n` is strictly
increasing (`m₋₂ ≥ 1`, `τ > 0`), so `sSup` is its maximum, and `sSup ∅ = 0` is the paper's rule. -/
noncomputable def stage (m : ℕ) : ℕ :=
  sSup {n : ℕ | (S.m n : ℝ) ≤ (1 - K.tau α / 4) * m}

end IsotropicDrift.ScaleParameters

end
