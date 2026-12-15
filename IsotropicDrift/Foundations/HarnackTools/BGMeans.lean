/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Means of powers and `eLpNorm`

Helper for the Bombieri–Giusti adapter: for a probability measure `ρ`, a positive function `w`
integrable on `T` and `0 < α ≤ 1`, the Bochner mean `(⨍_T w^α dρ)^{1/α}` is bounded by
`ρ(T)^{-1/α} ‖w‖_{L^α(T)}`.
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

theorem integrableOn_rpow_le_one {ρ : Measure X} [IsFiniteMeasure ρ] {T : Set X} {w : X → ℝ}
    (hw : Measurable w) (hpos : ∀ x, 0 < w x) (hint : IntegrableOn w T ρ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) : IntegrableOn (fun x => w x ^ α) T ρ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).integrableOn.add hint)
    ((hw.pow_const α).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos x).le _)]
  rcases le_total (w x) 1 with h | h
  · have := Real.rpow_le_one (hpos x).le h hα0.le
    simp only [Pi.add_apply]; linarith [hpos x]
  · have := Real.rpow_le_rpow_of_exponent_le h hα1
    simp only [Pi.add_apply, Real.rpow_one] at this ⊢; linarith

theorem ofReal_mean_rpow_le {ρ : Measure X} [IsFiniteMeasure ρ] {T : Set X} {w : X → ℝ}
    (hw : Measurable w) (hpos : ∀ x, 0 < w x) (hint : IntegrableOn w T ρ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {c0 : ℝ} (hc0 : 0 < c0) (hT : c0 ≤ ρ.real T) :
    ENNReal.ofReal ((⨍ y in T, w y ^ α ∂ρ) ^ (1 / α)) ≤
      ENNReal.ofReal (c0⁻¹ ^ (1 / α)) * eLpNorm w (ENNReal.ofReal α) (ρ.restrict T) := by
  have hI := integrableOn_rpow_le_one hw hpos hint hα0 hα1
  set I := ∫ y in T, w y ^ α ∂ρ with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (hpos x).le _
  have hmean : ⨍ y in T, w y ^ α ∂ρ ≤ c0⁻¹ * I := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc0 hT) hI0
  have hmean0 : 0 ≤ ⨍ y in T, w y ^ α ∂ρ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hI0
  have hαt : (ENNReal.ofReal α).toReal = α := ENNReal.toReal_ofReal hα0.le
  have hnorm : eLpNorm w (ENNReal.ofReal α) (ρ.restrict T) = ENNReal.ofReal (I ^ (1 / α)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hα0) (by simp)
      hw.aestronglyMeasurable, hαt, ← ENNReal.ofReal_rpow_of_nonneg
      hI0 (by positivity)]
    congr 1
    rw [hIdef, ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hpos x).le _)]
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal (hpos x).le, ENNReal.ofReal_rpow_of_nonneg (hpos x).le hα0.le]
  rw [hnorm, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.mul_rpow (by positivity) hI0]
  exact Real.rpow_le_rpow hmean0 hmean (by positivity)

end IsotropicDrift.Foundations.HarnackTools
