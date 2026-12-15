/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.InterpolationIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Power moment from the distribution at twice the split height
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

/-- The power layer-cake formula with a level (2t). Keeping the
factor outside the integral is convenient for a two-part split. -/
theorem lintegral_rpow_eq_integral_level_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℝ} (hg : AEMeasurable g μ) (hg₀ : ∀ x, 0 ≤ g x)
    {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ) =
      ENNReal.ofReal ((2 : ℝ) ^ p * p) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) * μ {x | 2 * t < g x} := by
  let f (x : X) := g x / 2
  have h₀ : ∀ x, 0 ≤ f x := fun x => div_nonneg (hg₀ x) (by norm_num)
  have hf : AEMeasurable f μ := hg.div_const _
  have hpow (x : X) : (∫ t in (0 : ℝ)..f x, t ^ (p - 1)) = f x ^ p / p := by
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
  have h := lintegral_comp_eq_lintegral_meas_lt_mul μ (ae_of_all _ h₀) hf
    (g := fun t => t ^ (p - 1))
    (fun _ _ => intervalIntegral.intervalIntegrable_rpow' (by linarith)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg ht.le _)
  simp only [hpow] at h
  have he (t : ℝ) : {x | t < f x} = {x | 2 * t < g x} := by
    ext x
    change t < g x / 2 ↔ 2 * t < g x
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  simp_rw [he, mul_comm (μ _)] at h
  rw [← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [f]
  rw [Real.div_rpow (hg₀ x) (by norm_num)]
  field_simp [hp.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p).ne']

end IsotropicDrift.Foundations.Bogovskii
