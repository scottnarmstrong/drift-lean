/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.KitSpec

/-!
# Joining statements under the construction prefixes

Two small joins used by the facts of the comparison estimate:

* `cmpb_forParamsK_and`: two `ForParamsK` statements that do not use their constant hold jointly;
* `cmpb_forConstructionsKC_of_forParamsK`: a `ForParamsK` statement whose constant `C` is chosen
  after the kit constants holds under `ForConstructionsKC`, with the same constant.
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.UpdateCompareB

open IsotropicDrift.Construction

variable {d : ℕ}

/-- Two `ForParamsK` statements which ignore their constant hold jointly. -/
theorem cmpb_forParamsK_and {Φ₁ Φ₂ : KitConstants d → ConstructionParams d → Kit d → Prop}
    (h₁ : ForParamsK fun κ _ p kit => Φ₁ κ p kit) (h₂ : ForParamsK fun κ _ p kit => Φ₂ κ p kit) :
    ForParamsK fun κ _ p kit => Φ₁ κ p kit ∧ Φ₂ κ p kit := by
  intro κ
  obtain ⟨C, hC, a⟩ := h₁ κ
  obtain ⟨_, -, b⟩ := h₂ κ
  refine ⟨C, hC, ?_⟩
  unfold EventuallyDim at a b ⊢
  filter_upwards [a, b] with γA a b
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
  intro S hS Lam hL1 hL2 kit hkit
  exact ⟨a S hS Lam hL1 hL2 kit hkit, b S hS Lam hL1 hL2 kit hkit⟩


/-- Implications transfer under `ForParamsK`, where the kit satisfies `KitSpec`. -/
theorem cmpb_forParamsK_mono {Ψ₁ Ψ₂ : KitConstants d → ℝ → ConstructionParams d → Kit d → Prop}
    (h : ForParamsK Ψ₁)
    (f : ∀ (κ : KitConstants d) (C : ℝ) (p : ConstructionParams d) (kit : Kit d),
      KitSpec κ p kit → Ψ₁ κ C p kit → Ψ₂ κ C p kit) :
    ForParamsK Ψ₂ := by
  intro κ
  obtain ⟨C, hC, a⟩ := h κ
  refine ⟨C, hC, ?_⟩
  unfold EventuallyDim at a ⊢
  filter_upwards [a] with γA a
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
  intro S hS Lam hL1 hL2 kit hkit
  exact f κ C _ kit hkit (a S hS Lam hL1 hL2 kit hkit)

/-- A `ForParamsK` statement holds under `ForConstructionsKC`, with the same constant. -/
theorem cmpb_forConstructionsKC_of_forParamsK {Φ : ℝ → ConstructionParams d → Kit d → Prop}
    (h : ForParamsK fun _ C p kit => Φ C p kit) :
    ForConstructionsKC fun C p kit _ _ _ _ => Φ C p kit := by
  intro κ
  obtain ⟨C, _, hC⟩ := h κ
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
  intro S hS Lam hL1 hL2 Ω _ P _ a' bs _ _ _ _ _ kit hkit
  exact a S hS Lam hL1 hL2 kit hkit

/-- A `ForParamsK` statement holds under `ForConstructionsKC`, with the constant `g C` for the constant
`C` of the `ForParamsK` statement. -/
theorem cmpb_forConstructionsKC_of_forParamsK_fun {Φ : ℝ → ConstructionParams d → Kit d → Prop}
    (g : ℝ → ℝ) (h : ForParamsK fun _ C p kit => Φ (g C) p kit) :
    ForConstructionsKC fun C p kit _ _ _ _ => Φ C p kit := by
  intro κ
  obtain ⟨C, _, hC⟩ := h κ
  refine ⟨g C, ?_⟩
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
  intro S hS Lam hL1 hL2 Ω _ P _ a' bs _ _ _ _ _ kit hkit
  exact a S hS Lam hL1 hL2 kit hkit

end IsotropicDrift.UpdateCompareB

end
