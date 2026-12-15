/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.Balls

/-!
# Frame lemmas for the run-form statements of `e.upd.overlap` and `e.upd.compare`

A statement on the hierarchy scales (`ForHierarchyScales`) holds under the construction prefix
`ForConstructionsK`.  The proof is the filter bookkeeping of the nine nested quantifiers.
-/

public section

open Filter

namespace IsotropicDrift.UpdateOverlapRun

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

/-- A statement on the hierarchy scales holds under the construction prefix. -/
theorem ovrun_fck_of_hierarchy
    {Θ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ForHierarchyScales d Θ) :
    ForConstructionsK (d := d) fun p _ _ _ _ _ => Θ p.K p.α p.S := by
  intro κ
  unfold ForHierarchyScales EventuallyDim EventuallyScales at h
  unfold EventuallyDim EventuallyScales
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize h K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  intro S hS Lam _ _ Ω _ P _ a bs _ _ _ _ _ kit _
  exact h S hS

/-- A statement about the parameters and the kit holds under `ForConstructionsK`; the constant of
`ForParamsK` is forgotten. -/
theorem ovrun_fck_of_forParamsK {Ψ : ConstructionParams d → Kit d → Prop}
    (h : ForParamsK fun _ _ p kit => Ψ p kit) :
    ForConstructionsK fun p kit _ _ _ _ => Ψ p kit := by
  intro κ
  obtain ⟨C, _, hC⟩ := h κ
  unfold EventuallyDim at hC ⊢
  filter_upwards [hC] with γA b
  filter_upwards [b] with cEff b
  filter_upwards [b] with rSep b
  filter_upwards [b] with cShell b
  filter_upwards [b] with cB b
  filter_upwards [b] with cCap b
  filter_upwards [b] with cDep b
  filter_upwards [b] with c0 b
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize b K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  unfold EventuallyScales at b ⊢
  filter_upwards [b] with m b
  filter_upwards [b] with η b
  intro S hS Lam hL1 hL2 Ω _ P _ a' bs henv hst hell hsd hsym kit hkit
  exact b S hS Lam hL1 hL2 kit hkit

end IsotropicDrift.UpdateOverlapRun

end
