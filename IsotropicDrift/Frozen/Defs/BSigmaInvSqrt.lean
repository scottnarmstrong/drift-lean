/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import IsotropicDrift.Frozen.Defs.Mat2

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- `𝐁_σ^{-1/2} = diag(σ^{-1/2} Id, σ^{1/2} Id)` for `σ > 0`. -/
noncomputable def bSigmaInvSqrt (σ : ℝ) : Mat2 d :=
  Matrix.fromBlocks ((Real.sqrt σ)⁻¹ • (1 : PDE.Mat d)) 0 0 (Real.sqrt σ • (1 : PDE.Mat d))

end IsotropicDrift

end
