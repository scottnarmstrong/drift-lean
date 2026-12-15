/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import IsotropicDrift.Frozen.Defs.Mat2

/-!
# The block matrix `𝐁_σ` and the reference scalar `σ_*` (Section 6, Section 3)

Not used by Theorem B; used by the state `σ₀ = σ_*(𝔼 𝐀(□_{m₀}; a))`.
-/

@[expose] public section



namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `𝐁_σ = diag(σ Id, σ⁻¹ Id)` (Section 6). -/
noncomputable def bSigma (σ : ℝ) : Mat2 d :=
  Matrix.fromBlocks (σ • (1 : PDE.Mat d)) 0 0 (σ⁻¹ • (1 : PDE.Mat d))


/-- `σ` is the reference scalar `σ_*(X)` of a matrix `X` whose diagonal blocks are `ξ₁ Id` and
`ξ₂ Id`: `σ = √(ξ₁/ξ₂)` (Section 3). Not used by Theorem B; used by the state
(`σ₀ = σ_*(𝔼 𝐀(□_{m₀}; a))`, Section 6). -/
def IsReferenceScalar (X : Mat2 d) (σ : ℝ) : Prop :=
  ∃ ξ₁ ξ₂ : ℝ, 0 < ξ₁ ∧ 0 < ξ₂ ∧ X.toBlocks₁₁ = ξ₁ • (1 : PDE.Mat d) ∧
    X.toBlocks₂₂ = ξ₂ • (1 : PDE.Mat d) ∧ σ = Real.sqrt (ξ₁ / ξ₂)

/-! ## 3. Parameters and scales (Appendix A; Section 3) -/


end IsotropicDrift.Construction

end
