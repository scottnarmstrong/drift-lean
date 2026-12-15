/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# Combining statements under the construction prefix with a constant

The constant is chosen after the kit constants (`ForConstructionsKC`); the new constant and the
conditions on the scales may depend on the kit constants and on the old constant (Section 13,
Section 4: "`C(d)` before the dimensional constants").
-/

public section

open MeasureTheory Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Combining statements under the construction prefix with a constant, the new constant and
the conditions on the scales being allowed to depend on the kit constants. -/
theorem instAsm_KC_of_env
    {Ψ₁ : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      Measure Ω → (Ω → Realization d) → Prop}
    {Ψ₂ Ψ : ℝ → ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      Measure Ω → (Ω → Realization d) → Prop}
    (h₁ : ForConstructionsK Ψ₁) (h₂ : ForConstructionsKC Ψ₂)
    (hstep : ∀ (κ : KitConstants d) (C : ℝ), ∃ C' : ℝ,
      ∃ Φ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop,
        ForHierarchyScales d Φ ∧
        ∀ (p : ConstructionParams d) (kit : Kit d) (Ω : Type) [MeasurableSpace Ω]
          (P : Measure Ω) (X : Ω → Realization d), 1 ≤ p.Lam → KitSpec κ p kit →
          Φ p.K p.α p.S → Ψ₁ p kit P X → Ψ₂ C p kit P X → Ψ C' p kit P X) :
    ForConstructionsKC Ψ := by
  intro κ
  obtain ⟨C, hC⟩ := h₂ κ
  obtain ⟨C', Φ, hΦ, hs⟩ := hstep κ C
  refine ⟨C', ?_⟩
  have h' := ((h₁ κ).and hC).and hΦ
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
  have h0 := h' K a b c e f E g h i
  have h2 := ((h0.1.1 α hα hαd).and (h0.1.2 α hα hαd)).and (h0.2 α hα hαd)
  unfold EventuallyScales at h2 ⊢
  filter_upwards [h2] with m h2
  filter_upwards [h2] with η h2
  intro S hS Lam hL1 hL2 Ω _ P _ a bs hE hSt hEl hSc hSy kit hk
  exact hs ⟨K, E, α, S, η, Lam⟩ kit Ω P (realize a bs) hL1 hk (h2 S hS).2
    ((h2 S hS).1.1 Lam hL1 hL2 Ω P a bs hE hSt hEl hSc hSy kit hk)
    ((h2 S hS).1.2 Lam hL1 hL2 Ω P a bs hE hSt hEl hSc hSy kit hk)

/-- As `instAsm_KC_of_env`, with two statements carrying constants. -/
theorem instAsm_KC_of_env₂
    {Ψ₁ : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      Measure Ω → (Ω → Realization d) → Prop}
    {Ψ₂ Ψ₃ Ψ : ℝ → ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      Measure Ω → (Ω → Realization d) → Prop}
    (h₁ : ForConstructionsK Ψ₁) (h₂ : ForConstructionsKC Ψ₂) (h₃ : ForConstructionsKC Ψ₃)
    (hstep : ∀ (κ : KitConstants d) (C₂ C₃ : ℝ), ∃ C' : ℝ,
      ∃ Φ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop,
        ForHierarchyScales d Φ ∧
        ∀ (p : ConstructionParams d) (kit : Kit d) (Ω : Type) [MeasurableSpace Ω]
          (P : Measure Ω) (X : Ω → Realization d), 1 ≤ p.Lam → KitSpec κ p kit →
          Φ p.K p.α p.S → Ψ₁ p kit P X → Ψ₂ C₂ p kit P X → Ψ₃ C₃ p kit P X → Ψ C' p kit P X) :
    ForConstructionsKC Ψ := by
  intro κ
  obtain ⟨C₂, hC₂⟩ := h₂ κ
  obtain ⟨C₃, hC₃⟩ := h₃ κ
  obtain ⟨C', Φ, hΦ, hs⟩ := hstep κ C₂ C₃
  refine ⟨C', ?_⟩
  have h' := (((h₁ κ).and hC₂).and hC₃).and hΦ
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
  have h0 := h' K a b c e f E g h i
  have h2 := ((((h0.1.1.1 α hα hαd).and (h0.1.1.2 α hα hαd)).and (h0.1.2 α hα hαd)).and
    (h0.2 α hα hαd))
  unfold EventuallyScales at h2 ⊢
  filter_upwards [h2] with m h2
  filter_upwards [h2] with η h2
  intro S hS Lam hL1 hL2 Ω _ P _ a bs hE hSt hEl hSc hSy kit hk
  exact hs ⟨K, E, α, S, η, Lam⟩ kit Ω P (realize a bs) hL1 hk (h2 S hS).2
    (((h2 S hS).1.1.1) Lam hL1 hL2 Ω P a bs hE hSt hEl hSc hSy kit hk)
    (((h2 S hS).1.1.2) Lam hL1 hL2 Ω P a bs hE hSt hEl hSc hSy kit hk)
    (((h2 S hS).1.2) Lam hL1 hL2 Ω P a bs hE hSt hEl hSc hSy kit hk)

end IsotropicDrift.Construction

end
