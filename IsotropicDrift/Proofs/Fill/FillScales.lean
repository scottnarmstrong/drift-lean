/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
import Mathlib.Tactic.Positivity

/-!
# The scale quantifier of the fills

The thresholds used by the fills are of the form met by the standing assumptions of Section 8:
the separation `R_sep` is large depending only on the dimension, and the base exponent is large
depending on the dimensional constants and `α`. No other dimensional constant enters.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `Ψ` holds for every separation `R_sep ≥ R(d)`, every `α > 1` and every base exponent beyond
a threshold depending on the dimensional constants and `α`. -/
@[expose] def ForFillScales (d : ℕ)
    (Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop) : Prop :=
  ∃ R : ℝ, ∀ K : DimensionalConstants d, R ≤ K.rSep → ∀ α : ℝ, 1 < α →
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → Ψ K α S

/-- Introduce the fill quantifier from a separation threshold and base thresholds. -/
theorem forFillScales_of_threshold
    {Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (R : ℝ) (h : ∀ K : DimensionalConstants d, R ≤ K.rSep → ∀ α : ℝ, 1 < α →
      ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → Ψ K α S) :
    ForFillScales d Ψ :=
  ⟨R, h⟩

/-- Combine two statements under the fill quantifier. -/
theorem forFillScales_and
    {P Q : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (hP : ForFillScales d P) (hQ : ForFillScales d Q) :
    ForFillScales d fun K α S => P K α S ∧ Q K α S := by
  obtain ⟨R, hP⟩ := hP
  obtain ⟨R', hQ⟩ := hQ
  refine ⟨max R R', fun K hK α hα => ?_⟩
  obtain ⟨N, hN⟩ := hP K ((le_max_left _ _).trans hK) α hα
  obtain ⟨N', hN'⟩ := hQ K ((le_max_right _ _).trans hK) α hα
  exact ⟨max N N', fun S hS => ⟨hN S ((le_max_left _ _).trans hS),
    hN' S ((le_max_right _ _).trans hS)⟩⟩

/-- Strengthen a statement under the fill quantifier by the sampling-scale separation
threshold. -/
theorem forFillScales_fillSeparation
    {P Q : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ForFillScales d P)
    (himp : ∀ K α S, 9 * cRad d ≤ K.rSep → P K α S → Q K α S) :
    ForFillScales d Q := by
  obtain ⟨R, h⟩ := h
  refine ⟨max R (9 * cRad d), fun K hK α hα => ?_⟩
  obtain ⟨N, hN⟩ := h K ((le_max_left _ _).trans hK) α hα
  exact ⟨N, fun S hS => himp K α S ((le_max_right _ _).trans hK) (hN S hS)⟩

end IsotropicDrift.Construction

end
