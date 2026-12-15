/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Proofs.UpdateBoundsA.Arith

/-!
# The eventual prefix with the extra constants

`BAt d Φ` is the common eventual part of the prefixes `ForConstructionsK`, `ForParamsK`,
`ForParameters` and `ForHierarchyScales`, with the constants `E` and `η` visible to `Φ`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The eventual prefix, with all the parameters visible. -/
def BAt (d : ℕ)
    (Φ : ∀ (K : DimensionalConstants d) (_ : ExtraConstants d) (α : ℝ), ScaleParameters K α →
      ℝ → Prop) : Prop :=
  EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    EventuallyScales (K := K) (α := α) fun S η => Φ K E α S η

theorem BAt.and {Φ Ψ : ∀ (K : DimensionalConstants d) (_ : ExtraConstants d) (α : ℝ),
      ScaleParameters K α → ℝ → Prop} (h : BAt d Φ) (h' : BAt d Ψ) :
    BAt d fun K E α S η => Φ K E α S η ∧ Ψ K E α S η := by
  unfold BAt EventuallyDim EventuallyScales at h h' ⊢
  filter_upwards [h, h'] with γA h h'
  filter_upwards [h, h'] with cEff h h'
  filter_upwards [h, h'] with rSep h h'
  filter_upwards [h, h'] with cShell h h'
  filter_upwards [h, h'] with cB h h'
  filter_upwards [h, h'] with cCap h h'
  filter_upwards [h, h'] with cDep h h'
  filter_upwards [h, h'] with c0 h h'
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize h K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize h' K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [h, h'] with m h h'
  filter_upwards [h, h'] with η h h'
  intro S hm
  exact ⟨h S hm, h' S hm⟩

theorem BAt.mono {Φ Ψ : ∀ (K : DimensionalConstants d) (_ : ExtraConstants d) (α : ℝ),
      ScaleParameters K α → ℝ → Prop} (h : BAt d Φ)
    (f : ∀ K E α S η, Φ K E α S η → Ψ K E α S η) : BAt d Ψ := by
  unfold BAt EventuallyDim EventuallyScales at h ⊢
  filter_upwards [h] with γA h
  filter_upwards [h] with cEff h
  filter_upwards [h] with rSep h
  filter_upwards [h] with cShell h
  filter_upwards [h] with cB h
  filter_upwards [h] with cCap h
  filter_upwards [h] with cDep h
  filter_upwards [h] with c0 h
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize h K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [h] with m h
  filter_upwards [h] with η h
  intro S hm
  exact f K E α S η (h S hm)

/-- A statement valid at the eventual scales is valid when the dimension constants and scales are
fixed in the usual order. -/
theorem BAt.of_hierarchy {Φ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ForHierarchyScales d Φ) : BAt d fun K _ α S _ => Φ K α S := h

/-- The absorptions of Section 11 for `Λ_n = C_d^{n+1}`, `M` and `r^{-τ}` (eventual in the base exponent). -/
theorem BAt.numeric (hd : 3 ≤ d) :
    BAt d fun K E α S _ => ∀ n : ℕ, 1 ≤ S.bigL n ∧
      E.cDepth ^ (n + 1) ≤ S.r n ^ (K.delta1 α / 10) ∧
      E.cDepth ^ (n + 1) * Mraw S n ≤ (K.cEff / 2) * (2 : ℝ) ^ (-((n : ℝ) + 5)) ∧
      16 * (n : ℝ) * S.r n ^ (-K.tau α) ≤ 1 := by
  unfold BAt EventuallyDim EventuallyScales
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  intro K _ _ _ _ _ E _ _ _ α hα _
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_update_numeric K hd hα E.cDepth (K.cEff / 2)
    (half_pos K.cEff_pos)
  filter_upwards [eventually_ge_atTop M] with m hm
  exact Eventually.of_forall fun η S hS => hM S (hS ▸ hm)

end IsotropicDrift.Construction

end
