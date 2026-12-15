/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Proofs.RepairConseq.Scales

/-!
# From deterministic parameter statements to the construction prefix

A statement that holds under `ForParameters` (dimensional constants, `α`, large scales, small `η`)
holds under the prefix `ForConstructionsK` of the run statements, whatever the kit, the measure and
the environment.
-/

public section

open Filter MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A deterministic parameter statement gives the run prefix. -/
theorem recordsBuild_forConstructionsK_of_forParameters {Q : ConstructionParams d → Prop}
    (h : ForParameters Q)
    (R : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] → Measure Ω →
      (Ω → Realization d) → Prop)
    (hR : ∀ (p : ConstructionParams d) (kit : Kit d) {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) (X : Ω → Realization d), Q p → R p kit P X) :
    ForConstructionsK R := by
  intro κ
  unfold ForParameters EventuallyDim EventuallyScales at h
  unfold EventuallyDim EventuallyScales
  filter_upwards [h] with γA h
  filter_upwards [h] with cEff h
  filter_upwards [h] with rSep h
  filter_upwards [h] with cShell h
  filter_upwards [h] with cB h
  filter_upwards [h] with cCap h
  filter_upwards [h] with cDep h
  filter_upwards [h] with c0 h
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize h K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  filter_upwards [h] with m h
  filter_upwards [h] with η h
  intro S hS Lam hLam hLam' Ω _ P _ a bs _ _ _ _ _ kit _
  exact hR ⟨K, E, α, S, η, Lam⟩ kit P (realize a bs) (h S hS Lam hLam hLam')

/-- Implication at fixed parameters. -/
theorem forParameters_imp {P Q : ConstructionParams d → Prop} (h : ForParameters P)
    (f : ∀ p, P p → Q p) : ForParameters Q :=
  forParameters_imp₂ h h fun p hp _ => f p hp

/-- A scale statement gives a parameter statement. -/
theorem ForHierarchyScales.toParameters
    {Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ForHierarchyScales d Ψ) :
    ForParameters fun p : ConstructionParams d => Ψ p.K p.α p.S := by
  unfold ForHierarchyScales EventuallyDim EventuallyScales at h
  unfold ForParameters EventuallyDim EventuallyScales
  filter_upwards [h] with γA h
  filter_upwards [h] with cEff h
  filter_upwards [h] with rSep h
  filter_upwards [h] with cShell h
  filter_upwards [h] with cB h
  filter_upwards [h] with cCap h
  filter_upwards [h] with cDep h
  filter_upwards [h] with c0 h
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize h K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  filter_upwards [h] with m h
  filter_upwards [h] with η h
  intro S hS Lam _ _
  exact h S hS

end IsotropicDrift.Construction

end
