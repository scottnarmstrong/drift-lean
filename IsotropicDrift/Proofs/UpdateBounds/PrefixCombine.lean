/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.KitSpec

/-!
# Combining a `ForParamsK` statement, a `ForHierarchyScales` statement and a scale threshold

The quantifier prefix of the deterministic statements about the kit (`ForParamsK`) and the
standing prefix of the hierarchy lemmas (`ForHierarchyScales`), with a base-exponent threshold
which may depend on the constants (including `C_cap`, `C_d`) chosen before the scales.
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- If `Ψ₁` holds in the `ForParamsK` prefix, `Ψ₂ κ γ` in the standing hierarchy prefix for some
datum `γ` (with property `P`, chosen after `κ`), and `Ψ` follows from both beyond a base-exponent
threshold depending on all earlier data, then `Ψ` holds in the `ForParamsK` prefix. -/
theorem forParamsK_of_and_threshold {Γ : Type*} {P : Γ → Prop}
    {Ψ₁ Ψ : KitConstants d → ℝ → ConstructionParams d → Kit d → Prop}
    {Ψ₂ : KitConstants d → Γ → ∀ K : DimensionalConstants d, ∀ α : ℝ,
      ScaleParameters K α → Prop}
    (h₁ : ForParamsK Ψ₁) (h₂ : ∀ κ : KitConstants d, ∃ γ : Γ, P γ ∧ ForHierarchyScales d (Ψ₂ κ γ))
    (h₃ : ∀ (κ : KitConstants d) (γ : Γ) (C : ℝ) (K : DimensionalConstants d)
      (E : ExtraConstants d) (α : ℝ), P γ → 1 ≤ C → 1 < α → α ≤ d / 2 →
      ∃ M : ℕ, ∀ (S : ScaleParameters K α), M ≤ S.mBase → ∀ η Lam : ℝ, η ≤ K.c0 → 1 ≤ Lam →
        Lam ≤ 1 + η → ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
        Ψ₁ κ C ⟨K, E, α, S, η, Lam⟩ kit → Ψ₂ κ γ K α S →
        Ψ κ C ⟨K, E, α, S, η, Lam⟩ kit) :
    ForParamsK Ψ := by
  intro κ
  obtain ⟨C, hC1, hP⟩ := h₁ κ
  obtain ⟨γ, hγ, h₂⟩ := h₂ κ
  refine ⟨C, hC1, ?_⟩
  unfold ForHierarchyScales at h₂
  unfold EventuallyDim EventuallyScales at hP h₂ ⊢
  filter_upwards [hP, h₂] with γA hP h₂
  filter_upwards [hP, h₂] with cEff hP h₂
  filter_upwards [hP, h₂] with rSep hP h₂
  filter_upwards [hP, h₂] with cShell hP h₂
  filter_upwards [hP, h₂] with cB hP h₂
  filter_upwards [hP, h₂] with cCap hP h₂
  filter_upwards [hP, h₂] with cDep hP h₂
  filter_upwards [hP, h₂] with c0 hP h₂
  intro K h₁ h₂' h₃' h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize hP K h₁ h₂' h₃' h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize h₂ K h₁ h₂' h₃' h₄ h₅ E h₆ h₇ h₈ α hα hαd
  obtain ⟨M, hM⟩ := h₃ κ γ C K E α hγ hC1 hα hαd
  filter_upwards [hP, h₂, eventually_ge_atTop M] with m hP h₂ hm
  filter_upwards [hP, h₂, Ioo_mem_nhdsGT K.c0_pos] with η hP h₂ hη
  intro S hS Lam hLam hLamη kit hkit
  exact hM S (hS ▸ hm) η Lam hη.2.le hLam hLamη kit hkit (hP S hS Lam hLam hLamη kit hkit) (h₂ S hS)

/-- As `forParamsK_of_and_threshold`, with a lower bound `T κ γ C_cap ≤ C_d` on the depth constant
(the prefix takes `C_d` large after `C_cap`). -/
theorem forParamsK_of_and_threshold_depth {Γ : Type*} {P : Γ → Prop}
    {Ψ₁ Ψ : KitConstants d → ℝ → ConstructionParams d → Kit d → Prop}
    {Ψ₂ : KitConstants d → Γ → ∀ K : DimensionalConstants d, ∀ α : ℝ,
      ScaleParameters K α → Prop}
    (T : KitConstants d → Γ → ℝ → ℝ)
    (h₁ : ForParamsK Ψ₁) (h₂ : ∀ κ : KitConstants d, ∃ γ : Γ, P γ ∧ ForHierarchyScales d (Ψ₂ κ γ))
    (h₃ : ∀ (κ : KitConstants d) (γ : Γ) (C : ℝ) (K : DimensionalConstants d)
      (E : ExtraConstants d) (α : ℝ), P γ → 1 ≤ C → T κ γ E.cCap ≤ E.cDepth → 1 < α → α ≤ d / 2 →
      ∃ M : ℕ, ∀ (S : ScaleParameters K α), M ≤ S.mBase → ∀ η Lam : ℝ, η ≤ K.c0 → 1 ≤ Lam →
        Lam ≤ 1 + η → ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
        Ψ₁ κ C ⟨K, E, α, S, η, Lam⟩ kit → Ψ₂ κ γ K α S →
        Ψ κ C ⟨K, E, α, S, η, Lam⟩ kit) :
    ForParamsK Ψ := by
  intro κ
  obtain ⟨C, hC1, hP⟩ := h₁ κ
  obtain ⟨γ, hγ, h₂⟩ := h₂ κ
  refine ⟨C, hC1, ?_⟩
  unfold ForHierarchyScales at h₂
  unfold EventuallyDim EventuallyScales at hP h₂ ⊢
  filter_upwards [hP, h₂] with γA hP h₂
  filter_upwards [hP, h₂] with cEff hP h₂
  filter_upwards [hP, h₂] with rSep hP h₂
  filter_upwards [hP, h₂] with cShell hP h₂
  filter_upwards [hP, h₂] with cB hP h₂
  filter_upwards [hP, h₂] with cCap hP h₂
  filter_upwards [hP, h₂, eventually_ge_atTop (T κ γ cCap)] with cDep hP h₂ hDep
  filter_upwards [hP, h₂] with c0 hP h₂
  intro K h₁ h₂' h₃' h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize hP K h₁ h₂' h₃' h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize h₂ K h₁ h₂' h₃' h₄ h₅ E h₆ h₇ h₈ α hα hαd
  obtain ⟨M, hM⟩ := h₃ κ γ C K E α hγ hC1 (by rw [h₇, h₈]; exact hDep) hα hαd
  filter_upwards [hP, h₂, eventually_ge_atTop M] with m hP h₂ hm
  filter_upwards [hP, h₂, Ioo_mem_nhdsGT K.c0_pos] with η hP h₂ hη
  intro S hS Lam hLam hLamη kit hkit
  exact hM S (hS ▸ hm) η Lam hη.2.le hLam hLamη kit hkit (hP S hS Lam hLam hLamη kit hkit) (h₂ S hS)

end IsotropicDrift.Construction

end
