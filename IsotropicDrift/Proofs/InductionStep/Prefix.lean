/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes

/-!
# Combining statements with a constant under the construction prefix

`ForConstructionsKC` statements choose an estimate constant `C` after the kit data. They are
combined with `ForConstructionsK` statements at the same parameters, kit and environment, and an
unused constant is forgotten again.
-/

public section

open Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A `ForConstructionsK` statement joins a `ForConstructionsKC` statement. -/
theorem ForConstructionsKC.and_K
    {Ψ₁ : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    {Ψ₂ : ℝ → ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    (h₁ : ForConstructionsK Ψ₁) (h₂ : ForConstructionsKC Ψ₂) :
    ForConstructionsKC fun C p kit _ _ P X => Ψ₁ p kit P X ∧ Ψ₂ C p kit P X := by
  intro κ
  obtain ⟨C, hC⟩ := h₂ κ
  refine ⟨C, ?_⟩
  have a := h₁ κ
  unfold EventuallyDim at a hC ⊢
  filter_upwards [a, hC] with γA a b
  filter_upwards [a, b] with cEff a b
  filter_upwards [a, b] with rSep a b
  filter_upwards [a, b] with cShell a b
  filter_upwards [a, b] with cB a b
  filter_upwards [a, b] with cCap a b
  filter_upwards [a, b] with cDep a b
  filter_upwards [a, b] with c0 a b
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize a K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize b K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  unfold EventuallyScales at a b ⊢
  filter_upwards [a, b] with m a b
  filter_upwards [a, b] with η a b
  intro S hS Lam hL1 hL2 Ω _ P _ a' bs henv hst hell hsd hsym kit hkit
  exact ⟨a S hS Lam hL1 hL2 Ω P a' bs henv hst hell hsd hsym kit hkit,
    b S hS Lam hL1 hL2 Ω P a' bs henv hst hell hsd hsym kit hkit⟩

/-- A family of `ForConstructionsK` statements indexed by the constant joins a
`ForConstructionsKC` statement. -/
theorem ForConstructionsKC.and_forall
    {Ψ₁ : ℝ → ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    {Ψ₂ : ℝ → ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    (h₁ : ∀ C, ForConstructionsK (Ψ₁ C)) (h₂ : ForConstructionsKC Ψ₂) :
    ForConstructionsKC fun C p kit _ _ P X => Ψ₁ C p kit P X ∧ Ψ₂ C p kit P X := by
  intro κ
  obtain ⟨C, hC⟩ := h₂ κ
  refine ⟨C, ?_⟩
  have a := h₁ C κ
  unfold EventuallyDim at a hC ⊢
  filter_upwards [a, hC] with γA a b
  filter_upwards [a, b] with cEff a b
  filter_upwards [a, b] with rSep a b
  filter_upwards [a, b] with cShell a b
  filter_upwards [a, b] with cB a b
  filter_upwards [a, b] with cCap a b
  filter_upwards [a, b] with cDep a b
  filter_upwards [a, b] with c0 a b
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize a K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize b K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  unfold EventuallyScales at a b ⊢
  filter_upwards [a, b] with m a b
  filter_upwards [a, b] with η a b
  intro S hS Lam hL1 hL2 Ω _ P _ a' bs henv hst hell hsd hsym kit hkit
  exact ⟨a S hS Lam hL1 hL2 Ω P a' bs henv hst hell hsd hsym kit hkit,
    b S hS Lam hL1 hL2 Ω P a' bs henv hst hell hsd hsym kit hkit⟩

/-- Implications transfer under the prefix with a constant. -/
theorem ForConstructionsKC.mono
    {Ψ₁ Ψ₂ : ℝ → ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    (h : ForConstructionsKC Ψ₁)
    (f : ∀ (C : ℝ) (p : ConstructionParams d) (kit : Kit d) {Ω : Type} [MeasurableSpace Ω]
      (P : MeasureTheory.Measure Ω) (X : Ω → Realization d), Ψ₁ C p kit P X → Ψ₂ C p kit P X) :
    ForConstructionsKC Ψ₂ := by
  intro κ
  obtain ⟨C, hC⟩ := h κ
  refine ⟨C, ?_⟩
  unfold EventuallyDim at hC ⊢
  filter_upwards [hC] with γA a
  filter_upwards [a] with cEff a
  filter_upwards [a] with rSep a
  filter_upwards [a] with cShell a
  filter_upwards [a] with cB a
  filter_upwards [a] with cCap a
  filter_upwards [a] with cDep a
  filter_upwards [a] with c0 a
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize a K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  unfold EventuallyScales at a ⊢
  filter_upwards [a] with m a
  filter_upwards [a] with η a
  intro S hS Lam hL1 hL2 Ω _ P _ a' bs henv hst hell hsd hsym kit hkit
  exact f C _ kit P _ (a S hS Lam hL1 hL2 Ω P a' bs henv hst hell hsd hsym kit hkit)

/-- A statement that does not use its constant holds under the prefix without one. -/
theorem ForConstructionsKC.toK
    {Ψ : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    (h : ForConstructionsKC fun _ => Ψ) : ForConstructionsK Ψ := by
  intro κ
  obtain ⟨_, hC⟩ := h κ
  exact hC

end IsotropicDrift.Construction

end
