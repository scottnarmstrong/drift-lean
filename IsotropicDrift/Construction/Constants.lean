/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParameters
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.ScaleParametersM
public import IsotropicDrift.Frozen.Defs.ScaleParametersMShifted
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Constants and their order (Appendix A)
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The dimensional constants that enter the construction or the statements of the construction, besides those of
`DimensionalConstants`: `C_b` of `l.drift` (the increment event), `C_cap` of `d.update` (the cap test) and the base
`C_d` of the depth factor `Λ_n = C_d^{n+1}`. -/
structure ExtraConstants (d : ℕ) where
  cDrift : ℝ
  cDrift_pos : 0 < cDrift
  cCap : ℝ
  cCap_pos : 0 < cCap
  cDepth : ℝ
  one_le_cDepth : 1 ≤ cDepth

/-- "For all dimensional constants chosen in the order of `d.parameters`": every constant in
turn is taken small (`γ_A`, `c_eff`, `c₀`) or large (`R_sep`, `C_shell`, `C_b`, `C_cap`, `C_d`)
enough, each threshold depending on the constants chosen before it, and on `d`. -/
def EventuallyDim (d : ℕ) (Φ : DimensionalConstants d → ExtraConstants d → Prop) : Prop :=
  ∀ᶠ γA in 𝓝[>] (0 : ℝ), ∀ᶠ cEff in 𝓝[>] (0 : ℝ), ∀ᶠ rSep in atTop, ∀ᶠ cShell in atTop,
  ∀ᶠ cB in atTop, ∀ᶠ cCap in atTop, ∀ᶠ cDep in atTop, ∀ᶠ c0 in 𝓝[>] (0 : ℝ),
    ∀ K : DimensionalConstants d, K.gammaA = γA → K.cEff = cEff → K.rSep = rSep →
      K.cShell = cShell → K.c0 = c0 →
    ∀ E : ExtraConstants d, E.cDrift = cB → E.cCap = cCap → E.cDepth = cDep → Φ K E

/-- "For every base exponent `m₋₂` large enough and then every `η` small enough", given the
dimensional constants and `α` (`d.parameters`: the base exponent, then `η₀` last). -/
def EventuallyScales {K : DimensionalConstants d} {α : ℝ}
    (Φ : ScaleParameters K α → ℝ → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ S : ScaleParameters K α, S.mBase = m → Φ S η

/-- The parameters of one construction. -/
structure ConstructionParams (d : ℕ) where
  K : DimensionalConstants d
  E : ExtraConstants d
  α : ℝ
  S : ScaleParameters K α
  η : ℝ
  Lam : ℝ

namespace ConstructionParams

variable (p : ConstructionParams d)

/-- `r_j` for `j ≥ -2`, indexed by `i = j + 2`. -/
noncomputable def rShifted (i : ℕ) : ℝ := (3 : ℝ) ^ p.S.mShifted i

/-- `ε_j = 10⁻⁴ r_j^{-τ}` for `j ≥ -2`, indexed by `i = j + 2`. -/
noncomputable def epsShifted (i : ℕ) : ℝ := p.rShifted i ^ (-p.K.tau p.α) / 10 ^ 4

/-- The factor of `ε_{n,n-k}`: `ε_{n,n} = ε_n`, `ε_{n,n-1} = 7ε_{n-1}`, `ε_{n,n-2} = 14ε_{n-2}`. -/
def epsFactor : ℕ → ℝ
  | 0 => 1
  | 1 => 7
  | _ => 14

/-- `ε_{n,n-k}`, `k ∈ {0,1,2}` (`e.ind.scales`). -/
noncomputable def epsLadder (n k : ℕ) : ℝ := epsFactor k * p.epsShifted (n + 2 - k)

end ConstructionParams


end IsotropicDrift.Construction

end
