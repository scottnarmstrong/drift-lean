/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensClose.FillFacts
import IsotropicDrift.Proofs.Fill.FieldPairs
public import IsotropicDrift.Proofs.Fill.FieldOperators
public import IsotropicDrift.Proofs.Fill.FillScales
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Measurability of the concrete field fills

The specification `FillISpec` records norm bounds for `𝓛` and `𝓛*` but not that their values are
measurable fields (a norm bound only bounds the Euclidean magnitude, and the orthogonality clause
(d) is a Bochner integral, which vanishes for non-integrable integrands). The concrete operators
`fillL`, `fillLs` do carry this: they are realized by a `FillFieldPair`, which records
`VecMemLp (4d)'` of both outputs on `L^{(4d)'}` inputs.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The concrete fills map `L^{(4d)'}` fields to `L^{(4d)'}` fields, at every scale of the fills. -/
theorem fillMeas_concrete (hd : 3 ≤ d) :
    ForFillScales d fun K α S =>
      ∀ (X : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (I : Set (Label d)) (Ω : Set (Vec d)),
        FillHypI ⟨K, X, α, S, η, Λ⟩ n I Ω → FillMeas (fillL hd) (fillLs hd) I Ω := by
  obtain ⟨C, hC, hPair⟩ := hierarchyFillInterior_pair hd
  apply forFillScales_fillSeparation hPair
  intro K α S _ hP X η Λ n I Ω ⟨hIfin, ⟨H, hH, hIH⟩, ⟨x₀, s, hs, hΩ⟩, hclos⟩
  obtain ⟨F, rfl⟩ : ∃ F : Finset (Label d), (↑F : Set (Label d)) = I :=
    ⟨hIfin.toFinset, by simp⟩
  subst hΩ
  have hΩo : IsOpen (cube x₀ s) := Foundations.PoincareForms.isOpen_cube x₀ s
  have hvol : volume (cube x₀ s) ≠ ⊤ := (Foundations.PoincareForms.volume_cube_lt_top x₀ hs).ne
  have hballs : fillBalls (↑F : Set (Label d)) 9 ⊆ cube x₀ s := subset_closure.trans hclos
  generalize cube x₀ s = Ω at hΩo hvol hballs hclos
  obtain ⟨L, A, hpair, -⟩ := hP n H F hH hIH Ω hΩo hvol hballs
  obtain ⟨-, -, ⟨K₀, hK₀, hb⟩, -⟩ := fillFieldPair_choice hd hΩo.measurableSet hvol hpair
  exact fun Y hY => ⟨(hb Y hY).1.1, (hb Y hY).2.1⟩

end IsotropicDrift.Construction

end
