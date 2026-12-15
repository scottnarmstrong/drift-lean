/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.DimensionalConstants

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The scale data of Definition `d.parameters` for the dimensional constants `K` and the exponent
`α > 1`: the base exponent `m₋₂ ∈ ℕ = {1, 2, …}` (Appendix A). -/
structure ScaleParameters (K : DimensionalConstants d) (α : ℝ) where
  one_lt_alpha : 1 < α
  mBase : ℕ
  one_le_mBase : 1 ≤ mBase

end IsotropicDrift

end
