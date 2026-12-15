/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry

/-!
# Quantifier prefixes of the statements of the construction (Appendix A)

The kit data `κ`, including both fixed bumps, come first. Then the dimensional constants follow in the
order of `d.parameters`, then `α`, the base exponent and `η`, then the contrast and the environment
under (A1)–(A4) with `λ = 1`, then the kit satisfying `KitSpec κ`.

* `ForConstructionsK`: the common prefix of the run statements.
* `ForConstructionsKC`: an estimate constant chosen after the fixed kit data and before the
  dimensional constants.
* `ForConstructionsScaleConstK`: with constants `c : Γ` depending on `(d, α)` and the scales but not
  on `η` (Section 15).
* `ForParamsK`: deterministic statements about the parameters and the kit (no environment, no run),
  with `κ` first and then `∃ C`, uniform in the dimensional constants.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The common prefix of the statements about a run: kit constants `κ` first, then the constants in the
order of `d.parameters`, then the contrast and the environment under (A1)–(A4), then the kit. -/
def ForConstructionsK
    (Ψ : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] → Measure Ω →
      (Ω → Realization d) → Prop) : Prop :=
  ∀ κ : KitConstants d,
  EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
  EventuallyScales (K := K) (α := α) fun S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d),
    IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P 1 Lam a →
    ScaleDecomposition P 1 η α a bs → SignedPermutationSymmetry P a bs →
  ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
    Ψ ⟨K, E, α, S, η, Lam⟩ kit P (realize a bs)

/-- As `ForConstructionsK`, with an estimate constant `C` chosen after the fixed kit data
and before the dimensional constants (Sections 13, 14 and 15). -/
def ForConstructionsKC
    (Ψ : ℝ → ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] → Measure Ω →
      (Ω → Realization d) → Prop) : Prop :=
  ∀ κ : KitConstants d, ∃ C : ℝ,
  EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
  EventuallyScales (K := K) (α := α) fun S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d),
    IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P 1 Lam a →
    ScaleDecomposition P 1 η α a bs → SignedPermutationSymmetry P a bs →
  ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
    Ψ C ⟨K, E, α, S, η, Lam⟩ kit P (realize a bs)

/-- "For all sufficiently large `m₋₂` there are constants `c : Γ` (depending on `d`, `α` and the
scales only) such that for all small `η` …" (Appendix A). -/
def EventuallyScalesConst {K : DimensionalConstants d} {α : ℝ} (Γ : Type)
    (Ψ : Γ → ScaleParameters K α → ℝ → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ S : ScaleParameters K α, S.mBase = m →
    ∃ c : Γ, ∀ᶠ η in 𝓝[>] (0 : ℝ), Ψ c S η

/-- As `ForConstructionsK`, with constants `c : Γ` depending on `(d, α)` and the scales, but not on
`η`, the contrast, the environment or the kit (Section 15). -/
def ForConstructionsScaleConstK (Γ : Type)
    (Ψ : Γ → ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] → Measure Ω →
      (Ω → Realization d) → Prop) : Prop :=
  ∀ κ : KitConstants d,
  EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
  EventuallyScalesConst (K := K) (α := α) Γ fun c S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d),
    IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P 1 Lam a →
    ScaleDecomposition P 1 η α a bs → SignedPermutationSymmetry P a bs →
  ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
    Ψ c ⟨K, E, α, S, η, Lam⟩ kit P (realize a bs)

/-- The prefix for deterministic statements about the parameters and the kit (no environment, no
run): the kit constants `κ` first, then `C(d)`, uniform in the dimensional constants, then the
dimensional constants in order, `α`, the scales and `η`, then the kit. -/
def ForParamsK (Ψ : KitConstants d → ℝ → ConstructionParams d → Kit d → Prop) : Prop :=
  ∀ κ : KitConstants d, ∃ C : ℝ, 1 ≤ C ∧
  EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
  EventuallyScales (K := K) (α := α) fun S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
  ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit → Ψ κ C ⟨K, E, α, S, η, Lam⟩ kit

/-- The prefix of deterministic consequences of the construction (Section 13). -/
def ForParameters (Ψ : ConstructionParams d → Prop) : Prop :=
  EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
  EventuallyScales (K := K) (α := α) fun S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
    Ψ ⟨K, E, α, S, η, Lam⟩

/-- The prefix of deterministic consequences with a constant `C(d)` (Section 13) chosen before
the dimensional constants. -/
def ForParametersC (Ψ : ℝ → ConstructionParams d → Prop) : Prop :=
  ∃ C : ℝ, ForParameters (Ψ C)

end IsotropicDrift.Construction

end
