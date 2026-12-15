/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes

/-!
# The construction prefix at a fixed kit constant

`ForConstructionsAt κ Ψ` is the body of `ForConstructionsK Ψ` for one `κ`, so that
`ForConstructionsK Ψ ↔ ∀ κ, ForConstructionsAt κ Ψ`. A statement proved at a constant `κ'` above
the prefix constant `κ` (the kit specification passes from `κ` to `κ'`) is combined with
statements valid under the prefix at `κ`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The body of `ForConstructionsK` for one fixed `κ`. -/
@[expose] def ForConstructionsAt (κ : KitConstants d)
    (Ψ : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] → Measure Ω →
      (Ω → Realization d) → Prop) : Prop :=
  EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
  EventuallyScales (K := K) (α := α) fun S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d),
    IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P 1 Lam a →
    ScaleDecomposition P 1 η α a bs → SignedPermutationSymmetry P a bs →
  ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
    Ψ ⟨K, E, α, S, η, Lam⟩ kit P (realize a bs)

theorem forConstructionsK_iff (Ψ : ConstructionParams d → Kit d → ∀ {Ω : Type},
      [MeasurableSpace Ω] → Measure Ω → (Ω → Realization d) → Prop) :
    ForConstructionsK Ψ ↔ ∀ κ, ForConstructionsAt κ Ψ := Iff.rfl

/-- The prefix at one `κ`. -/
theorem ForConstructionsK.at {Ψ : ConstructionParams d → Kit d → ∀ {Ω : Type},
      [MeasurableSpace Ω] → Measure Ω → (Ω → Realization d) → Prop}
    (h : ForConstructionsK Ψ) (κ : KitConstants d) : ForConstructionsAt κ Ψ := h κ

end IsotropicDrift.Construction

end
