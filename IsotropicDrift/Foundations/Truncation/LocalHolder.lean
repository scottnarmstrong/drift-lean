/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Localized Hölder estimate

The scalar L²ᵈ to L² restriction estimate used on active levels in both
truncation tests.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Truncation

/-- Restricting an L²ᵈ function to a set S in a finite measure space gives
an L² seminorm with gain μ(S)^((d-1)/(2d)). -/
theorem toReal_eLpNorm_two_restrict_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {d : ℕ} (hd : 3 ≤ d)
    {F : X → ℝ} (hF : MemLp F (ENNReal.ofReal (2 * (d : ℝ))) μ) (S : Set X) :
    (eLpNorm F 2 (μ.restrict S)).toReal ≤
      (eLpNorm F (ENNReal.ofReal (2 * (d : ℝ))) μ).toReal *
        (μ S).toReal ^ (((d : ℝ) - 1) / (2 * d)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (d : ℝ)) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hd'])
  have he : 1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal (2 * (d : ℝ))).toReal =
      ((d : ℝ) - 1) / (2 * d) := by
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat]
    have hd₀ : (d : ℝ) ≠ 0 := by linarith only [hd']
    field_simp
  have hle := (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
    hF.aestronglyMeasurable.restrict (μ := μ.restrict S)).trans
    (mul_le_mul_left (eLpNorm_mono_measure F Measure.restrict_le_self) _)
  rw [Measure.restrict_apply_univ, he] at hle
  have htop : μ S ^ (((d : ℝ) - 1) / (2 * d)) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg
      (div_nonneg (by linarith only [hd']) (by positivity))
      (measure_lt_top μ S).ne).ne
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top htop) hle
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h

end IsotropicDrift.Foundations.Truncation
