/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The two distribution integrals in weak-type interpolation

Splitting a function at height (t) leads to two nonnegative integrals.
Tonelli gives exact constants for the contribution above and below
the split when (1<p<2).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

private theorem lintegral_rpow_Ioo {a q : ℝ} (ha : 0 < a) (hq : -1 < q) :
    (∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ q)) =
      ENNReal.ofReal (a ^ (q + 1) / (q + 1)) := by
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl hq),
      Real.zero_rpow (by linarith : q + 1 ≠ 0), sub_zero]
  · exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) hq).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _

private theorem lintegral_rpow_Ici {a q : ℝ} (ha : 0 < a) (hq : q < -1) :
    (∫⁻ t in Ici a, ENNReal.ofReal (t ^ q)) =
      ENNReal.ofReal (-(a ^ (q + 1)) / (q + 1)) := by
  rw [← restrict_Ioi_eq_restrict_Ici, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    exact integral_Ioi_rpow_of_lt hq ha
  · exact integrableOn_Ioi_rpow_of_lt hq ha
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (ha.trans ht).le _

private theorem large_distribution_inner (p a : ℝ) (hp : 1 < p) (ha : 0 ≤ a) :
    (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (p - 2)) * (Iio a).indicator (fun _ => ENNReal.ofReal a) t) =
      ENNReal.ofReal ((p - 1)⁻¹) * ENNReal.ofReal (a ^ p) := by
  by_cases ha' : a = 0
  · simp [ha', Real.zero_rpow (by linarith : p ≠ 0)]
  have ha₀ := lt_of_le_of_ne ha (Ne.symm ha')
  have he (t : ℝ) :
      ENNReal.ofReal (t ^ (p - 2)) * (Iio a).indicator (fun _ => ENNReal.ofReal a) t =
        (Iio a).indicator (fun s => ENNReal.ofReal a * ENNReal.ofReal (s ^ (p - 2))) t := by
    by_cases ht : t ∈ Iio a
    · simp only [indicator_of_mem ht, mul_comm]
    · simp only [indicator_of_notMem ht, mul_zero]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    show Iio a ∩ Ioi (0 : ℝ) = Ioo 0 a by ext; simp [and_comm],
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rpow_Ioo ha₀ (by linarith), show p - 2 + 1 = p - 1 by ring]
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hp.le))]
  congr 1
  rw [show a ^ p = a ^ (p - 1 + 1) by rw [sub_add_cancel], Real.rpow_add ha₀, Real.rpow_one]
  ring

private theorem small_distribution_inner (p a : ℝ) (hp₁ : 1 < p) (hp : p < 2) (ha : 0 ≤ a) :
    (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (p - 3)) * (Ici a).indicator (fun _ => ENNReal.ofReal (a ^ 2)) t) =
      ENNReal.ofReal ((2 - p)⁻¹) * ENNReal.ofReal (a ^ p) := by
  by_cases ha' : a = 0
  · simp [ha', Real.zero_rpow (by linarith : p ≠ 0)]
  have ha₀ := lt_of_le_of_ne ha (Ne.symm ha')
  have he (t : ℝ) :
      ENNReal.ofReal (t ^ (p - 3)) * (Ici a).indicator (fun _ => ENNReal.ofReal (a ^ 2)) t =
        (Ici a).indicator (fun s => ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (s ^ (p - 3))) t := by
    by_cases ht : t ∈ Ici a
    · simp only [indicator_of_mem ht, mul_comm]
    · simp only [indicator_of_notMem ht, mul_zero]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    show Ici a ∩ Ioi (0 : ℝ) = Ici a from inter_eq_left.mpr (fun _ ht => ha₀.trans_le ht), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rpow_Ici ha₀ (by linarith), show p - 3 + 1 = p - 2 by ring]
  rw [← ENNReal.ofReal_mul (sq_nonneg a),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hp.le))]
  congr 1
  rw [show a ^ p = a ^ (p - 2 + 2) by rw [sub_add_cancel], Real.rpow_add ha₀, Real.rpow_two]
  field_simp [show p - 2 ≠ 0 by linarith, show 2 - p ≠ 0 by linarith]
  ring

/-- Integrating the (L^1) contribution of the large part of the data
over all split heights. -/
theorem lintegral_distribution_large {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {f : X → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) *
      ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) =
      ENNReal.ofReal ((p - 1)⁻¹) * ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ := by
  let H (t : ℝ) (x : X) := ENNReal.ofReal (t ^ (p - 2)) *
    (Iio (f x)).indicator (fun _ => ENNReal.ofReal (f x)) t
  have hm : Measurable (Function.uncurry H) := by
    let E : Set (ℝ × X) := {y | y.1 < f y.2}
    have hE : MeasurableSet E := measurableSet_lt measurable_fst (hf.comp measurable_snd)
    have he : Function.uncurry H = E.indicator
      (fun y => ENNReal.ofReal (y.1 ^ (p - 2)) * ENNReal.ofReal (f y.2)) := by
      funext y
      by_cases hy : y ∈ E
      · simp only [Function.uncurry, H, indicator_of_mem hy,
          indicator_of_mem (show y.1 ∈ Iio (f y.2) from hy)]
      · simp only [Function.uncurry, H, indicator_of_notMem hy,
          indicator_of_notMem (show y.1 ∉ Iio (f y.2) from hy), mul_zero]
    rw [he]
    apply Measurable.indicator _ hE
    fun_prop
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), (∫⁻ x, H t x ∂μ) ∂volume := by
      apply lintegral_congr
      intro t
      rw [← lintegral_indicator (measurableSet_lt measurable_const hf),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro x
      by_cases ht : t < f x
      · simp only [H, indicator_of_mem (show x ∈ {x | t < f x} from ht),
          indicator_of_mem (show t ∈ Iio (f x) from ht)]
      · simp only [H, indicator_of_notMem (show x ∉ {x | t < f x} from ht),
          indicator_of_notMem (show t ∉ Iio (f x) from ht)]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), H t x ∂volume) ∂μ :=
      lintegral_lintegral_swap (μ := volume.restrict (Ioi 0)) (ν := μ) (f := H) hm.aemeasurable
    _ = _ := by
      dsimp only [H]
      simp only [large_distribution_inner p _ hp (h₀ _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Integrating the squared (L^2) contribution of the small part of
the data over all split heights. -/
theorem lintegral_distribution_small {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {f : X → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x)
    {p : ℝ} (hp₁ : 1 < p) (hp : p < 2) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 3)) *
      ∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x ^ 2) ∂μ) =
      ENNReal.ofReal ((2 - p)⁻¹) * ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ := by
  let H (t : ℝ) (x : X) := ENNReal.ofReal (t ^ (p - 3)) *
    (Ici (f x)).indicator (fun _ => ENNReal.ofReal (f x ^ 2)) t
  have hm : Measurable (Function.uncurry H) := by
    let E : Set (ℝ × X) := {y | f y.2 ≤ y.1}
    have hE : MeasurableSet E := measurableSet_le (hf.comp measurable_snd) measurable_fst
    have he : Function.uncurry H = E.indicator
      (fun y => ENNReal.ofReal (y.1 ^ (p - 3)) * ENNReal.ofReal (f y.2 ^ 2)) := by
      funext y
      by_cases hy : y ∈ E
      · simp only [Function.uncurry, H, indicator_of_mem hy,
          indicator_of_mem (show y.1 ∈ Ici (f y.2) from hy)]
      · simp only [Function.uncurry, H, indicator_of_notMem hy,
          indicator_of_notMem (show y.1 ∉ Ici (f y.2) from hy), mul_zero]
    rw [he]
    apply Measurable.indicator _ hE
    fun_prop
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), (∫⁻ x, H t x ∂μ) ∂volume := by
      apply lintegral_congr
      intro t
      rw [← lintegral_indicator (measurableSet_le hf measurable_const),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro x
      by_cases ht : f x ≤ t
      · simp only [H, indicator_of_mem (show x ∈ {x | f x ≤ t} from ht),
          indicator_of_mem (show t ∈ Ici (f x) from ht)]
      · simp only [H, indicator_of_notMem (show x ∉ {x | f x ≤ t} from ht),
          indicator_of_notMem (show t ∉ Ici (f x) from ht)]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), H t x ∂volume) ∂μ :=
      lintegral_lintegral_swap (μ := volume.restrict (Ioi 0)) (ν := μ) (f := H) hm.aemeasurable
    _ = _ := by
      dsimp only [H]
      simp only [small_distribution_inner p _ hp₁ hp (h₀ _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end IsotropicDrift.Foundations.Bogovskii
