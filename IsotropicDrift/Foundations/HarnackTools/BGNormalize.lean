/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Average

/-! # Normalising a finite measure to a probability measure

Helper for the Bombieri–Giusti adapter: `ρ = (μ S)⁻¹ • μ.restrict S` for a set `S` of finite
positive measure is a probability measure, and on subsets of `S` integrals are rescaled by
`(μ S)⁻¹` while means are unchanged.
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The normalisation of `μ` on `S`. -/
@[expose] noncomputable def normalizeOn (μ : Measure X) (S : Set X) : Measure X :=
  (μ S)⁻¹ • μ.restrict S

theorem isProbabilityMeasure_normalizeOn {μ : Measure X} {S : Set X} (h0 : μ S ≠ 0)
    (htop : μ S ≠ ⊤) : IsProbabilityMeasure (normalizeOn μ S) := by
  refine ⟨?_⟩
  simp only [normalizeOn, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

theorem restrict_normalizeOn {μ : Measure X} {S T : Set X} (hTS : T ⊆ S) :
    (normalizeOn μ S).restrict T = (μ S)⁻¹ • μ.restrict T := by
  simp only [normalizeOn, Measure.restrict_smul, Measure.restrict_restrict_of_subset hTS]

theorem normalizeOn_apply {μ : Measure X} {S T : Set X} (hTS : T ⊆ S) :
    normalizeOn μ S T = (μ S)⁻¹ * μ T := by
  rw [← Measure.restrict_apply_univ, restrict_normalizeOn hTS]
  simp

theorem setIntegral_normalizeOn {μ : Measure X} {S T : Set X} (hTS : T ⊆ S) (g : X → ℝ) :
    ∫ x in T, g x ∂(normalizeOn μ S) = (μ.real S)⁻¹ * ∫ x in T, g x ∂μ := by
  rw [restrict_normalizeOn hTS, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

theorem setAverage_normalizeOn {μ : Measure X} {S T : Set X} (hTS : T ⊆ S) (hS0 : μ S ≠ 0)
    (hStop : μ S ≠ ⊤) (g : X → ℝ) :
    ⨍ x in T, g x ∂(normalizeOn μ S) = ⨍ x in T, g x ∂μ := by
  rw [setAverage_eq, setAverage_eq, setIntegral_normalizeOn hTS]
  have hr : (normalizeOn μ S).real T = (μ.real S)⁻¹ * μ.real T := by
    rw [measureReal_def, normalizeOn_apply hTS, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
  have hSr : 0 < μ.real S := ENNReal.toReal_pos hS0 hStop
  rw [hr, smul_eq_mul, smul_eq_mul, mul_inv, inv_inv]
  field_simp

end IsotropicDrift.Foundations.HarnackTools
