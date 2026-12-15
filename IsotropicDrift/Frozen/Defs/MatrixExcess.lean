/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.Mat2
public import IsotropicDrift.Frozen.Defs.BSigmaInvSqrt
public import IsotropicDrift.Frozen.Defs.LambdaMax

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The excess `𝓔(X; σ) = [λ_max(𝐁_σ^{-1/2} X 𝐁_σ^{-1/2}) - 1]_+` of a symmetric positive definite
`X` (Section 6, `e.excess.def`). -/
noncomputable def matrixExcess (X : Mat2 d) (σ : ℝ) : ℝ :=
  max (lambdaMax (bSigmaInvSqrt σ * X * bSigmaInvSqrt σ) - 1) 0

end IsotropicDrift

end
