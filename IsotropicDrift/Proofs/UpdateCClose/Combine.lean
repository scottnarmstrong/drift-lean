/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCClose.Prefix
public import IsotropicDrift.Proofs.KitMonotone.Specs
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# Combining statements under the prefix at a fixed constant

`ForConstructionsAt.and`, `.mono` and `.of_params`: the filter bookkeeping of the nine nested
quantifiers of `ForConstructionsK`, for one fixed `κ`. `.of_params` takes a statement about the
parameters and the kit, valid for the kits with `KitSpec κ'` for some `κ' ≥ κ` (the constants
chosen after `κ`), to the prefix at `κ`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Two statements valid under the prefix at `κ` are valid together. -/
theorem ForConstructionsAt.and {κ : KitConstants d}
    {Ψ₁ Ψ₂ : ConstructionParams d → Kit d → ∀ {Ω : Type},
      [MeasurableSpace Ω] → Measure Ω → (Ω → Realization d) → Prop}
    (h₁ : ForConstructionsAt κ Ψ₁) (h₂ : ForConstructionsAt κ Ψ₂) :
    ForConstructionsAt κ fun p kit _ _ P X => Ψ₁ p kit P X ∧ Ψ₂ p kit P X := by
  have h := EventuallyDim.and h₁ h₂
  unfold ForConstructionsAt EventuallyDim at h ⊢
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  intro K a b c e f E g h' i α hα hαd
  have := h K a b c e f E g h' i
  have h1 := this.1 α hα hαd
  have h2 := this.2 α hα hαd
  have h3 := h1.and h2
  unfold EventuallyScales at h3 ⊢
  filter_upwards [h3] with _ h3
  filter_upwards [h3] with η h3
  intro S hS Lam hL1 hL2 Ω _ P _ a bs hE hSt hEl hSc hSy kit hk
  exact ⟨(h3 S hS).1 Lam hL1 hL2 Ω P a bs hE hSt hEl hSc hSy kit hk,
    (h3 S hS).2 Lam hL1 hL2 Ω P a bs hE hSt hEl hSc hSy kit hk⟩

/-- Monotonicity of the prefix at `κ`. -/
theorem ForConstructionsAt.mono {κ : KitConstants d}
    {Ψ Ψ' : ConstructionParams d → Kit d → ∀ {Ω : Type},
      [MeasurableSpace Ω] → Measure Ω → (Ω → Realization d) → Prop}
    (h : ForConstructionsAt κ Ψ)
    (himp : ∀ p kit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Realization d),
      KitSpec κ p kit → Ψ p kit P X → Ψ' p kit P X) :
    ForConstructionsAt κ Ψ' := by
  unfold ForConstructionsAt EventuallyDim at h ⊢
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  intro K a b c e f E g h' i α hα hαd
  have h1 := h K a b c e f E g h' i α hα hαd
  unfold EventuallyScales at h1 ⊢
  filter_upwards [h1] with m h1
  filter_upwards [h1] with η h1
  intro S hS Lam hL1 hL2 Ω _ P _ a bs hE hSt hEl hSc hSy kit hk
  exact himp _ _ P _ hk (h1 S hS Lam hL1 hL2 Ω P a bs hE hSt hEl hSc hSy kit hk)

/-- A statement about the parameters and the kit, valid for the kits with `KitSpec κ'`, holds under
the prefix at every `κ ≤ κ'`. -/
theorem ForConstructionsAt.of_params {κ κ' : KitConstants d} (hκ : κ ≤ κ')
    {Θ : ∀ (K : DimensionalConstants d) (_ : ExtraConstants d) (α : ℝ), ScaleParameters K α →
      ℝ → ℝ → Kit d → Prop}
    (h : EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
      EventuallyScales (K := K) (α := α) fun S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
      ∀ kit : Kit d, KitSpec κ' ⟨K, E, α, S, η, Lam⟩ kit → Θ K E α S η Lam kit) :
    ForConstructionsAt κ fun p kit _ _ _ _ => Θ p.K p.E p.α p.S p.η p.Lam kit := by
  unfold EventuallyDim at h
  unfold ForConstructionsAt EventuallyDim
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  intro K a b c e f E g h' i α hα hαd
  have h1 := h K a b c e f E g h' i α hα hαd
  unfold EventuallyScales at h1 ⊢
  filter_upwards [h1] with m h1
  filter_upwards [h1] with η h1
  intro S hS Lam hL1 hL2 Ω _ P _ a bs hE hSt hEl hSc hSy kit hk
  exact h1 S hS Lam hL1 hL2 kit (hk.mono hκ)

end IsotropicDrift.Construction

end
