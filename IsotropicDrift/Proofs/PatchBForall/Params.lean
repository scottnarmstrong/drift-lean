/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes

/-!
# Adding a hierarchy-scale fact to a statement with the prefix `ForParamsK`

A statement `Ψ` with the prefix `ForParamsK` can be strengthened by a fact `P κ K α S` that holds
eventually in the dimensional constants and scales (for every floor constant), without changing the
constant `C` of `Ψ`.
-/

public section

open Filter

namespace IsotropicDrift.Proofs.PatchBForall

open Construction

variable {d : ℕ}

theorem forParamsK_of_hierarchy
    {Ψ Φ : KitConstants d → ℝ → ConstructionParams d → Kit d → Prop}
    {P : KitConstants d → ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (hΨ : ForParamsK Ψ) (hP : ∀ κ, ForHierarchyScales d (P κ))
    (hmain : ∀ (κ : KitConstants d) (C : ℝ) (p : ConstructionParams d) (kit : Kit d),
      1 ≤ C → Ψ κ C p kit → P κ p.K p.α p.S → KitSpec κ p kit → Φ κ C p kit) :
    ForParamsK Φ := by
  intro κ
  obtain ⟨C, hC, hX⟩ := hΨ κ
  refine ⟨C, hC, ?_⟩
  have hP' := hP κ
  unfold ForHierarchyScales EventuallyDim EventuallyScales at hP'
  unfold EventuallyDim EventuallyScales at hX ⊢
  filter_upwards [hP', hX] with γA hP' hX
  filter_upwards [hP', hX] with cEff hP' hX
  filter_upwards [hP', hX] with rSep hP' hX
  filter_upwards [hP', hX] with cShell hP' hX
  filter_upwards [hP', hX] with cB hP' hX
  filter_upwards [hP', hX] with cCap hP' hX
  filter_upwards [hP', hX] with cDep hP' hX
  filter_upwards [hP', hX] with c0 hP' hX
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [hP' K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd,
    hX K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd] with m hP' hX
  filter_upwards [hP', hX] with η hP' hX
  intro S hS Lam hLam₁ hLam₂ kit hkit
  exact hmain κ C _ kit hC (hX S hS Lam hLam₁ hLam₂ kit hkit) (hP' S hS) hkit

end IsotropicDrift.Proofs.PatchBForall

end
