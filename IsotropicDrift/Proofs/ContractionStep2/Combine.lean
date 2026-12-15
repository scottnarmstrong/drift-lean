/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Holes.ScaleBounds
public import IsotropicDrift.Construction.Prefixes

/-! # Combining statements under the construction prefix

Two statements that hold under `ForConstructionsK` hold together, and a statement valid for
every large enough base exponent can be added to the conclusion. -/

public section

open Filter Set
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem EventuallyDim.and {Φ₁ Φ₂ : DimensionalConstants d → ExtraConstants d → Prop}
    (h₁ : EventuallyDim d Φ₁) (h₂ : EventuallyDim d Φ₂) :
    EventuallyDim d fun K E => Φ₁ K E ∧ Φ₂ K E := by
  unfold EventuallyDim at *
  filter_upwards [h₁, h₂] with _ h₁ h₂
  filter_upwards [h₁, h₂] with _ h₁ h₂
  filter_upwards [h₁, h₂] with _ h₁ h₂
  filter_upwards [h₁, h₂] with _ h₁ h₂
  filter_upwards [h₁, h₂] with _ h₁ h₂
  filter_upwards [h₁, h₂] with _ h₁ h₂
  filter_upwards [h₁, h₂] with _ h₁ h₂
  filter_upwards [h₁, h₂] with _ h₁ h₂
  intro K a b c e f E g h i
  exact ⟨h₁ K a b c e f E g h i, h₂ K a b c e f E g h i⟩

theorem EventuallyScales.and {K : DimensionalConstants d} {α : ℝ}
    {Φ₁ Φ₂ : ScaleParameters K α → ℝ → Prop}
    (h₁ : EventuallyScales Φ₁) (h₂ : EventuallyScales Φ₂) :
    EventuallyScales fun S η => Φ₁ S η ∧ Φ₂ S η := by
  unfold EventuallyScales at *
  filter_upwards [h₁, h₂] with _ h₁ h₂
  filter_upwards [h₁, h₂] with _ h₁ h₂
  intro S hS
  exact ⟨h₁ S hS, h₂ S hS⟩

/-- Two statements valid under the construction prefix are valid together. -/
theorem ForConstructionsK.and {Ψ₁ Ψ₂ : ConstructionParams d → Kit d → ∀ {Ω : Type},
      [MeasurableSpace Ω] → MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    (h₁ : ForConstructionsK Ψ₁) (h₂ : ForConstructionsK Ψ₂) :
    ForConstructionsK fun p kit _ _ P X => Ψ₁ p kit P X ∧ Ψ₂ p kit P X := by
  intro κ
  have h := (h₁ κ).and (h₂ κ)
  unfold EventuallyDim at h ⊢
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

/-- A statement valid for every large base exponent can be added to the conclusion. -/
theorem ForConstructionsK.and_scales {Ψ : ConstructionParams d → Kit d → ∀ {Ω : Type},
      [MeasurableSpace Ω] → MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    (h : ForConstructionsK Ψ)
    (Θ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop)
    (hΘ : ∀ (K : DimensionalConstants d) (α : ℝ), 1 < α →
      ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → Θ K α S) :
    ForConstructionsK fun p kit _ _ P X => Θ p.K p.α p.S ∧ Ψ p kit P X := by
  intro κ
  have h' := h κ
  unfold EventuallyDim at h' ⊢
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  intro K a b c e f E g h i α hα hαd
  have h1 := h' K a b c e f E g h i α hα hαd
  obtain ⟨M, hM⟩ := hΘ K α hα
  unfold EventuallyScales at h1 ⊢
  filter_upwards [h1, eventually_ge_atTop M] with m h1 hm
  filter_upwards [h1] with η h1
  intro S hS Lam hL1 hL2 Ω _ P _ a bs hE hSt hEl hSc hSy kit hk
  exact ⟨hM S (hS ▸ hm), h1 S hS Lam hL1 hL2 Ω P a bs hE hSt hEl hSc hSy kit hk⟩

/-- Monotonicity of the construction prefix. -/
theorem ForConstructionsK.mono {Ψ Ψ' : ConstructionParams d → Kit d → ∀ {Ω : Type},
      [MeasurableSpace Ω] → MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    (h : ForConstructionsK Ψ)
    (himp : ∀ p kit {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
      (X : Ω → Realization d), Ψ p kit P X → Ψ' p kit P X) :
    ForConstructionsK Ψ' := by
  intro κ
  have h' := h κ
  unfold EventuallyDim at h' ⊢
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  intro K a b c e f E g h i α hα hαd
  have h1 := h' K a b c e f E g h i α hα hαd
  unfold EventuallyScales at h1 ⊢
  filter_upwards [h1] with m h1
  filter_upwards [h1] with η h1
  intro S hS Lam hL1 hL2 Ω _ P _ a bs hE hSt hEl hSc hSy kit hk
  exact himp _ _ P _ (h1 S hS Lam hL1 hL2 Ω P a bs hE hSt hEl hSc hSy kit hk)

theorem ForHierarchyScales.of_eventually_mBase
    (Θ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop)
    (hΘ : ∀ (K : DimensionalConstants d) (α : ℝ), 1 < α →
      ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → Θ K α S) :
    ForHierarchyScales d Θ := by
  unfold ForHierarchyScales EventuallyDim
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  intro K _ _ _ _ _ E _ _ _ α hα _
  obtain ⟨M, hM⟩ := hΘ K α hα
  unfold EventuallyScales
  filter_upwards [eventually_ge_atTop M] with m hm
  exact Eventually.of_forall fun η S hS => hM S (hS ▸ hm)

/-- Prove a statement under the construction prefix from one that already holds under it, a
deterministic statement about the scales, and the environment hypotheses (with `0 < η < c₀`,
`1 ≤ Λ ≤ 1 + η`). -/
theorem ForConstructionsK.of_env {Ψ₁ Ψ : ConstructionParams d → Kit d → ∀ {Ω : Type},
      [MeasurableSpace Ω] → MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    (h₁ : ForConstructionsK Ψ₁)
    (Φ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop)
    (hH : ForHierarchyScales d Φ)
    (hmain : ∀ (κ : KitConstants d) (p : ConstructionParams d) (kit : Kit d) (Ω : Type)
      [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
      (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d),
      1 < p.α → p.α ≤ d / 2 → 0 < p.η → p.η < p.K.c0 → 1 ≤ p.Lam → p.Lam ≤ 1 + p.η →
      IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P 1 p.Lam a →
      ScaleDecomposition P 1 p.η p.α a bs → SignedPermutationSymmetry P a bs →
      KitSpec κ p kit → Φ p.K p.α p.S → Ψ₁ p kit P (realize a bs) → Ψ p kit P (realize a bs)) :
    ForConstructionsK Ψ := by
  intro κ
  have h' := (h₁ κ).and hH
  unfold EventuallyDim at h' ⊢
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  intro K a b c e f E g h i α hα hαd
  have h1 := h' K a b c e f E g h i
  have h2 := (h1.1 α hα hαd).and (h1.2 α hα hαd)
  unfold EventuallyScales at h2 ⊢
  filter_upwards [h2] with m h2
  have hPos : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hLt : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η < K.c0 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds K.c0_pos)
  filter_upwards [h2, hPos, hLt] with η h2 hη hη'
  intro S hS Lam hL1 hL2 Ω _ P _ a bs hE hSt hEl hSc hSy kit hk
  exact hmain κ ⟨K, E, α, S, η, Lam⟩ kit Ω P a bs hα hαd hη hη' hL1 hL2 hE hSt hEl hSc hSy hk
    (h2 S hS).2 ((h2 S hS).1 Lam hL1 hL2 Ω P a bs hE hSt hEl hSc hSy kit hk)

end IsotropicDrift.Construction
