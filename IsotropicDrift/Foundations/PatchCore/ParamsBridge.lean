/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# From the standing scale prefix to the kit prefix

A statement proved for all sufficiently small/large constants, scales and for every extra-constant
bundle `E` with `E.cDepth ≥ T` yields the statement under the prefix `ForParamsK` (the constant `C(d)`
is chosen after the kit constants `κ`, and `C_d` is taken large after the other dimensional constants).
-/

public section

open Filter

namespace IsotropicDrift.Foundations.PatchCore

open Construction

variable {d : ℕ}

/-- Bridge from `ForHierarchyScales` to `ForParamsK`. -/
theorem patch_forParamsK
    {Ψ : KitConstants d → ℝ → ConstructionParams d → Kit d → Prop}
    (h : ∀ κ : KitConstants d, ∃ (C T : ℝ), 1 ≤ C ∧
      ∃ P : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop,
        ForHierarchyScales d P ∧
        ∀ (K : DimensionalConstants d) (α : ℝ) (S : ScaleParameters K α) (E : ExtraConstants d)
          (η Lam : ℝ) (kit : Kit d), P K α S → T ≤ E.cDepth →
          KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit → Ψ κ C ⟨K, E, α, S, η, Lam⟩ kit) :
    ForParamsK Ψ := by
  intro κ
  obtain ⟨C, T, hC, P, hP, hΨ⟩ := h κ
  refine ⟨C, hC, ?_⟩
  unfold ForHierarchyScales at hP
  unfold EventuallyDim EventuallyScales at hP ⊢
  filter_upwards [hP] with γA hP
  filter_upwards [hP] with cEff hP
  filter_upwards [hP] with rSep hP
  filter_upwards [hP] with cShell hP
  filter_upwards [hP] with cB hP
  filter_upwards [hP] with cCap hP
  filter_upwards [hP, eventually_ge_atTop T] with cDep hP hT
  filter_upwards [hP] with c0 hP
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [hP K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd] with m hm
  filter_upwards [hm] with η hη
  intro S hS Lam _ _ kit hkit
  exact hΨ K α S E η Lam kit (hη S hS) (h₈ ▸ hT) hkit

end IsotropicDrift.Foundations.PatchCore
