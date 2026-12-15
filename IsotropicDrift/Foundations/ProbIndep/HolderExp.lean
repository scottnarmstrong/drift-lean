/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Hölder for exponential moments of a finite sum

`∫ exp(∑ S i) ≤ ∏ (∫ exp(S i / w i))^{w i}` for weights `w i > 0` with `∑ w i ≤ 1`
(Section 14, Step 8). The exponential moments on the right must be finite: the inequality
is false without integrability (a non-integrable factor has Bochner integral `0`).
-/

@[expose] public section

open MeasureTheory

namespace IsotropicDrift.Foundations

variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma ofReal_exp_pow (x w : ℝ) (hw : 0 < w) :
    ENNReal.ofReal (Real.exp (x / w)) ^ w = ENNReal.ofReal (Real.exp x) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, div_mul_cancel₀ _ hw.ne']

/-- List Hölder for exponential moments, `∑ w i ≤ 1`. The integrability hypothesis `hint` is
needed (and is the only addition to the displayed statement). -/
theorem integral_exp_sum_le_prod {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι)
    (S : ι → Ω → ℝ) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (hsum : ∑ i ∈ s, w i ≤ 1)
    (hS : ∀ i ∈ s, Measurable (S i))
    (hint : ∀ i ∈ s, Integrable (fun ω => Real.exp (S i ω / w i)) P) :
    ∫ ω, Real.exp (∑ i ∈ s, S i ω) ∂P ≤ ∏ i ∈ s, (∫ ω, Real.exp (S i ω / w i) ∂P) ^ w i := by
  set f : ι → Ω → ENNReal := fun i ω => ENNReal.ofReal (Real.exp (S i ω / w i)) with hf
  have hfm : ∀ i ∈ s, AEMeasurable (f i) P := fun i hi =>
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((hS i hi).div_const _))).aemeasurable
  have hH := ENNReal.lintegral_mul_prod_norm_pow_le (μ := P) s (g := fun _ => (1 : ENNReal))
    (f := f) aemeasurable_const hfm (1 - ∑ i ∈ s, w i) (p := w) (by ring)
    (by linarith) (fun i hi => (hw i hi).le)
  have hlhs : ∀ ω, (1 : ENNReal) ^ (1 - ∑ i ∈ s, w i) * ∏ i ∈ s, f i ω ^ w i =
      ENNReal.ofReal (Real.exp (∑ i ∈ s, S i ω)) := by
    intro ω
    rw [ENNReal.one_rpow, one_mul]
    simp only [hf]
    rw [Finset.prod_congr rfl fun i hi => ofReal_exp_pow _ _ (hw i hi),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
  simp only [hlhs] at hH
  simp only [lintegral_const, measure_univ, mul_one, ENNReal.one_rpow, one_mul] at hH
  have hfin : ∀ i ∈ s, ∫⁻ ω, f i ω ∂P ≠ ⊤ := fun i hi =>
    by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint i hi)
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_ne_top
  have hprod_fin : ∏ i ∈ s, (∫⁻ ω, f i ω ∂P) ^ w i ≠ ⊤ :=
    ENNReal.prod_ne_top fun i hi => ENNReal.rpow_ne_top_of_nonneg (hw i hi).le (hfin i hi)
  have hL : ∫ ω, Real.exp (∑ i ∈ s, S i ω) ∂P =
      (∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ s, S i ω)) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Real.measurable_exp.comp (Finset.measurable_sum s fun i hi => hS i hi)).aestronglyMeasurable
  have hR : ∀ i ∈ s, ∫ ω, Real.exp (S i ω / w i) ∂P = (∫⁻ ω, f i ω ∂P).toReal := fun i hi =>
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (hint i hi).aestronglyMeasurable
  rw [hL, Finset.prod_congr rfl fun i hi => by rw [hR i hi]]
  calc _ ≤ (∏ i ∈ s, (∫⁻ ω, f i ω ∂P) ^ w i).toReal := ENNReal.toReal_mono hprod_fin hH
    _ = _ := by
      rw [ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun i hi => (ENNReal.toReal_rpow _ _).symm

end IsotropicDrift.Foundations

end
