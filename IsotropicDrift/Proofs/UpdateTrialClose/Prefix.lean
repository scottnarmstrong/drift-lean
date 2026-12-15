/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.UpdateBounds.PrefixCombine

/-!
# From `EventuallyDim` to the prefix `ForParamsK`

A deterministic statement which holds, for all dimensional constants chosen in order, for every
contrast `1 ≤ Λ ≤ 1 + c₀` and every kit, holds in the prefix `ForParamsK` of the statements
about the parameters and the kit. So does a consequence of a `ForParamsK` statement and a
statement at large scales.
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A statement at large scales, uniform in `1 ≤ Λ ≤ 1 + c₀`, holds in the `ForParamsK` prefix
(with the constant `C(d)` of the prefix equal to `1`). -/
theorem trialClose_forParamsK_of_eventuallyDim
    {Ψ : KitConstants d → ℝ → ConstructionParams d → Kit d → Prop}
    (h : ∀ κ : KitConstants d, EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
      EventuallyScales (K := K) (α := α) fun S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + K.c0 →
        ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
          Ψ κ 1 ⟨K, E, α, S, η, Lam⟩ kit) :
    ForParamsK Ψ := by
  intro κ
  refine ⟨1, le_rfl, ?_⟩
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_) (h κ)
  have h := h α hα hαd
  unfold EventuallyScales at h ⊢
  filter_upwards [h] with m hm
  filter_upwards [hm, Ioo_mem_nhdsGT K.c0_pos] with η hη hη0
  intro S hS Lam hL hLη kit hkit
  exact hη S hS Lam hL (hLη.trans (by linarith only [hη0.2])) kit hkit

/-- A consequence of a statement in the `ForParamsK` prefix and of a statement at large base
scales (which may depend on the kit constants) holds in the `ForParamsK` prefix. -/
theorem trialClose_forParamsK_of_hierarchy
    {Ψ₁ Ψ : KitConstants d → ℝ → ConstructionParams d → Kit d → Prop}
    {Ψ₂ : KitConstants d → ∀ K : DimensionalConstants d, ∀ α : ℝ, ScaleParameters K α → Prop}
    (h₁ : ForParamsK Ψ₁) (h₂ : ∀ κ : KitConstants d, ForHierarchyScales d (Ψ₂ κ))
    (h₃ : ∀ (κ : KitConstants d) (C : ℝ) (K : DimensionalConstants d) (E : ExtraConstants d)
      (α : ℝ) (S : ScaleParameters K α) (η Lam : ℝ) (kit : Kit d), 1 ≤ C → 1 ≤ Lam →
      Lam ≤ 1 + K.c0 → KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
      Ψ₁ κ C ⟨K, E, α, S, η, Lam⟩ kit → Ψ₂ κ K α S → Ψ κ C ⟨K, E, α, S, η, Lam⟩ kit) :
    ForParamsK Ψ := by
  refine forParamsK_of_and_threshold (Γ := Unit) (P := fun _ => True)
    (Ψ₂ := fun κ _ => Ψ₂ κ) h₁ (fun κ => ⟨(), trivial, h₂ κ⟩) ?_
  intro κ _ C K E α _ hC _ _
  refine ⟨0, fun S _ η Lam hη hL hLη kit hkit h1 h2 => ?_⟩
  exact h₃ κ C K E α S η Lam kit hC hL (hLη.trans (by linarith only [hη])) hkit h1 h2

/-- As `trialClose_forParamsK_of_hierarchy`, with a lower bound `T C_cap ≤ C_d` on the depth
constant (the prefix takes `C_d` large after `C_cap`). -/
theorem trialClose_forParamsK_of_hierarchy_depth
    {Ψ₁ Ψ : KitConstants d → ℝ → ConstructionParams d → Kit d → Prop}
    {Ψ₂ : KitConstants d → ∀ K : DimensionalConstants d, ∀ α : ℝ, ScaleParameters K α → Prop}
    (T : ℝ → ℝ) (h₁ : ForParamsK Ψ₁) (h₂ : ∀ κ : KitConstants d, ForHierarchyScales d (Ψ₂ κ))
    (h₃ : ∀ (κ : KitConstants d) (C : ℝ) (K : DimensionalConstants d) (E : ExtraConstants d)
      (α : ℝ) (S : ScaleParameters K α) (η Lam : ℝ) (kit : Kit d), T E.cCap ≤ E.cDepth →
      KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
      Ψ₁ κ C ⟨K, E, α, S, η, Lam⟩ kit → Ψ₂ κ K α S → Ψ κ C ⟨K, E, α, S, η, Lam⟩ kit) :
    ForParamsK Ψ := by
  refine forParamsK_of_and_threshold_depth (Γ := Unit) (P := fun _ => True)
    (Ψ₂ := fun κ _ => Ψ₂ κ) (fun _ _ => T) h₁ (fun κ => ⟨(), trivial, h₂ κ⟩) ?_
  intro κ _ C K E α _ _ hdepth _ _
  refine ⟨0, fun S _ η Lam _ _ _ kit hkit h1 h2 => ?_⟩
  exact h₃ κ C K E α S η Lam kit hdepth hkit h1 h2

end IsotropicDrift.Construction

end
