/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoverProb.MinimalScale
import IsotropicDrift.Foundations.CoverProb.CoverEvents

/-!
# The two dyadic minimal scales for the cover events

The conditional probability assertion in Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

open MeasureTheory Set
open scoped ENNReal

/-- The minimal scales of Section 15 and the tails of Section 15.
G is failure of clause (a), M and M₀ are failures of clause (b) at the
logarithmic threshold and at zero, and T is failure of clause (c).
Their respective bounds are Section 15. The given Rgood is
any lower cutoff for those estimates, including the choice in Section 15. -/
theorem cover_minimal_scales {d : ℕ} (hd : 3 ≤ d) (RD Rgood C₁ c₁ C₂ C₃ : ℝ)
    (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    ∃ R₀ C c : ℝ, RD ≤ R₀ ∧ Rgood ≤ R₀ ∧ 1 ≤ R₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {bad : Set Ω}, MeasurableSet bad → P bad = 0 →
        ∀ (G M M₀ T : ℕ → Set Ω),
          (∀ j, MeasurableSet (G j)) → (∀ j, MeasurableSet (M j)) →
          (∀ j, MeasurableSet (M₀ j)) → (∀ j, MeasurableSet (T j)) →
          (∀ j, M j ⊆ M₀ j) →
          (∀ j, R₀ ≤ (2 : ℝ)^j →
            P (G j) ≤ ENNReal.ofReal (C₁ * Real.exp (-c₁ * (Real.log ((2 : ℝ)^j))^2))) →
          (∀ j, R₀ ≤ (2 : ℝ)^j →
            P (M j) ≤ ENNReal.ofReal ((4 : ℝ)^d * Real.exp (-(Real.log ((2 : ℝ)^j))^3))) →
          (∀ j, R₀ ≤ (2 : ℝ)^j →
            P (M₀ j) ≤ ENNReal.ofReal (C₂ * ((2 : ℝ)^j) ^ (-(99999 * d : ℝ)))) →
          (∀ j, R₀ ≤ (2 : ℝ)^j →
            P (T j) ≤ ENNReal.ofReal (C₃ * ((2 : ℝ)^j) ^ (-(11999 * d : ℝ)))) →
          let Xbd := failureScale R₀ bad (fun j => (G j ∪ M j)ᶜ)
          let X := failureScale R₀ bad (fun j => (G j ∪ M₀ j ∪ T j)ᶜ)
          Measurable Xbd ∧ Measurable X ∧
          (∀ ω, ENNReal.ofReal R₀ ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
          ∀ R : ℝ, 1 ≤ R →
            P {ω | ENNReal.ofReal R < Xbd ω} ≤ ENNReal.ofReal (C * Real.exp (-c * (Real.log R)^2)) ∧
            P {ω | ENNReal.ofReal R < X ω} ≤ ENNReal.ofReal (C * R ^ (-(10000 * d : ℝ))) := by
  let R₀ := max (max RD Rgood) (max 4 (Real.exp 1))
  have hRD : RD ≤ R₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hRgood : Rgood ≤ R₀ := (le_max_right _ _).trans (le_max_left _ _)
  have h4 : 4 ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have he : Real.exp 1 ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C₀, c₀, hC₀, hc₀, hA⟩ := measure_cover_failures (d := d) C₁ c₁ C₂ C₃ hC₁ hc₁ hC₂ hC₃
  obtain ⟨C, c, hC, hc, htail⟩ := minimal_scale_tails hd h4 hC₀ hc₀
  refine ⟨R₀, C, c, hRD, hRgood, (by norm_num : (1 : ℝ) ≤ 4).trans h4, hC, hc, ?_⟩
  intro Ω _ P _ bad hb hb₀ G M M₀ T hG hM hM₀ hT hsub hGtail hMtail hM₀tail hTtail
  have h (j : ℕ) (hj : R₀ ≤ (2 : ℝ)^j) :=
    hA ((2 : ℝ)^j) (he.trans hj) (G j) (M j) (M₀ j) (T j)
      (hGtail j hj) (hMtail j hj) (hM₀tail j hj) (hTtail j hj)
  have hinc (j : ℕ) : (G j ∪ M j) ⊆ (G j ∪ M₀ j ∪ T j) :=
    (union_subset_union_right (G j) (hsub j)).trans subset_union_left
  apply htail hb hb₀ (fun j => (G j ∪ M j)ᶜ) (fun j => (G j ∪ M₀ j ∪ T j)ᶜ)
    (fun j => ((hG j).union (hM j)).compl) (fun j => (((hG j).union (hM₀ j)).union (hT j)).compl)
    (fun j => compl_subset_compl_of_subset (hinc j))
  · intro j hj
    simpa only [compl_compl] using (h j hj).1
  · intro j hj
    simpa only [compl_compl] using (h j hj).2

end IsotropicDrift.CoverProb
