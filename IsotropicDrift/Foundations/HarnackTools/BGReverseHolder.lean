/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # From a sup bound to a reverse Hölder inequality

Helper for the Bombieri–Giusti adapter: an essential-supremum bound
`f ≤ B^{1/α} ‖f‖_{L^α(T)}` on `S ⊆ T` implies
`‖f‖_{L^1(S)} ≤ B^{1/α - 1} ‖f‖_{L^α(T)}` for `0 < α ≤ 1`.
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- A bound `f ≤ B^{1/α}‖f‖_{L^α(T)}` a.e. on `S ⊆ T` gives
`‖f‖_{L^1(S)} ≤ B^{1/α-1}‖f‖_{L^α(T)}`. -/
theorem eLpNorm_one_le_of_sup (ρ : Measure X) {S T : Set X} (hS : MeasurableSet S) (hST : S ⊆ T)
    {f : X → ℝ} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    {B α : ℝ} (hB : 0 < B) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hsup : ∀ᵐ x ∂ρ, x ∈ S → ENNReal.ofReal (f x) ≤
      ENNReal.ofReal B ^ (1 / α) * eLpNorm f (ENNReal.ofReal α) (ρ.restrict T)) :
    eLpNorm f 1 (ρ.restrict S) ≤
      ENNReal.ofReal (B ^ (1 / α - 1)) * eLpNorm f (ENNReal.ofReal α) (ρ.restrict T) := by
  set N := eLpNorm f (ENNReal.ofReal α) (ρ.restrict T) with hN
  by_cases hNtop : N = ⊤
  · rw [hNtop, ENNReal.mul_top]
    · exact le_top
    · simpa using Real.rpow_pos_of_pos hB _
  have hαt : (ENNReal.ofReal α).toReal = α := ENNReal.toReal_ofReal hα0.le
  have hen : ∀ x, ‖f x‖ₑ = ENNReal.ofReal (f x) := fun x => by
    rw [Real.enorm_eq_ofReal (hpos x).le]
  have hNint : N ^ α = ∫⁻ x in T, ENNReal.ofReal (f x) ^ α ∂ρ := by
    rw [hN, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hα0) (by simp)
      hf.aestronglyMeasurable, hαt, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hα0.ne',
      ENNReal.rpow_one]
    simp only [hen]
  set M := ENNReal.ofReal B ^ (1 / α) * N with hM
  have hpt : ∀ x, x ∈ S → ENNReal.ofReal (f x) ≤ M → ENNReal.ofReal (f x) ≤
      M ^ (1 - α) * ENNReal.ofReal (f x) ^ α := by
    intro x _ hx
    calc ENNReal.ofReal (f x) = ENNReal.ofReal (f x) ^ (1 - α) * ENNReal.ofReal (f x) ^ α := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hα0.le, sub_add_cancel, ENNReal.rpow_one]
      _ ≤ M ^ (1 - α) * ENNReal.ofReal (f x) ^ α := by
          gcongr
  have h1 : eLpNorm f 1 (ρ.restrict S) ≤ M ^ (1 - α) * ∫⁻ x in S, ENNReal.ofReal (f x) ^ α ∂ρ := by
    rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable, ← lintegral_const_mul'' _ (by
      fun_prop)]
    · refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae hsup, ae_restrict_mem hS] with x hx hxS
      rw [hen]
      exact hpt x hxS (hx hxS)
  have h2 : ∫⁻ x in S, ENNReal.ofReal (f x) ^ α ∂ρ ≤ N ^ α := by
    rw [hNint]; exact lintegral_mono_set hST
  calc eLpNorm f 1 (ρ.restrict S) ≤ M ^ (1 - α) * N ^ α := h1.trans (by gcongr)
    _ = ENNReal.ofReal (B ^ (1 / α - 1)) * N := by
      rw [hM, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hα0.le, sub_add_cancel, ENNReal.rpow_one,
        ← ENNReal.ofReal_rpow_of_pos hB]
      congr 2
      field_simp

end IsotropicDrift.Foundations.HarnackTools
