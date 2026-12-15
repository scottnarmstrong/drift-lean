/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Low-amplitude tails in the strong singular integral estimate

For the skew-potential construction the strong estimate below exponent two uses the (L^2) estimate
on the part of the input below a height. Integrating that low tail in the
height gives precisely the (q)th input moment.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

private theorem lintegral_Ici_rpow_low {a q : ℝ} (ha : 0 < a) (hq : q < 2) :
    (∫⁻ t in Ici a, ENNReal.ofReal (t ^ (q - 3))) =
      ENNReal.ofReal (a ^ (q - 2) / (2 - q)) := by
  have hq' : q - 3 < -1 := by linarith only [hq]
  rw [← restrict_Ioi_eq_restrict_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hq' ha),
    integral_Ioi_rpow_of_lt hq' ha,
    show q - 3 + 1 = q - 2 by ring, show q - 2 = -(2 - q) by ring, neg_div_neg_eq]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Real.rpow_nonneg (ha.trans ht).le _

/-- The exact low-tail moment identity at exponents (1<q<2). The
integrals are extended, so finite input norm is unnecessary for this identity. -/
theorem lintegral_low_tail_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {f : α → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {q : ℝ} (hq : 1 < q) (hq₂ : q < 2) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 3)) *
      ∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x ^ 2) ∂μ) =
        ENNReal.ofReal (2 - q)⁻¹ * ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let A : ℝ × α → ℝ≥0∞ := fun p =>
    if f p.2 ≤ p.1 then ENNReal.ofReal (p.1 ^ (q - 3)) * ENNReal.ofReal (f p.2 ^ 2) else 0
  have hA : Measurable A := by
    change Measurable (fun p : ℝ × α => if f p.2 ≤ p.1 then
      ENNReal.ofReal (p.1 ^ (q - 3)) * ENNReal.ofReal (f p.2 ^ 2) else 0)
    exact Measurable.ite (measurableSet_le (hf.comp measurable_snd) measurable_fst)
      (by fun_prop) measurable_const
  have hright (t : ℝ) : (∫⁻ x, A (t, x) ∂μ) =
      ENNReal.ofReal (t ^ (q - 3)) * ∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x ^ 2) ∂μ := by
    have hm : MeasurableSet {x | f x ≤ t} := measurableSet_le hf measurable_const
    rw [← lintegral_indicator hm]
    have he (x : α) : A (t, x) =
        ENNReal.ofReal (t ^ (q - 3)) *
          {x | f x ≤ t}.indicator (fun x => ENNReal.ofReal (f x ^ 2)) x := by
      by_cases hx : f x ≤ t
      · rw [indicator_of_mem (show x ∈ {y | f y ≤ t} from hx)]
        simp only [A, hx, ite_true]
      · rw [indicator_of_notMem (show x ∉ {y | f y ≤ t} from hx), mul_zero]
        simp only [A, hx, ite_false]
    simp_rw [he]
    exact lintegral_const_mul _ ((hf.pow_const (2 : ℕ)).ennreal_ofReal.indicator hm)
  have hleft (x : α) : (∫⁻ t, A (t, x) ∂ν) =
      ENNReal.ofReal (2 - q)⁻¹ * ENNReal.ofReal (f x ^ q) := by
    by_cases hx : f x = 0
    · simp only [A, hx, zero_pow two_ne_zero, ENNReal.ofReal_zero, mul_zero, ite_self,
        lintegral_zero, Real.zero_rpow (by linarith only [hq] : q ≠ 0)]
    have hx₀ : 0 < f x := lt_of_le_of_ne (hfn x) (Ne.symm hx)
    have he (t : ℝ) : A (t, x) = (Ici (f x)).indicator
        (fun t => ENNReal.ofReal (t ^ (q - 3)) * ENNReal.ofReal (f x ^ 2)) t := by
      by_cases ht : f x ≤ t
      · rw [indicator_of_mem (show t ∈ Ici (f x) from ht)]
        simp only [A, ht, ite_true]
      · rw [indicator_of_notMem (show t ∉ Ici (f x) from ht)]
        simp only [A, ht, ite_false]
    simp_rw [he]
    rw [lintegral_indicator measurableSet_Ici, show ν.restrict (Ici (f x)) = volume.restrict (Ici (f x)) by
      have hsub : Ici (f x) ⊆ Ioi (0 : ℝ) := fun _ ht => hx₀.trans_le ht
      rw [Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr hsub]]
    have hm : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (q - 3))) := by fun_prop
    rw [lintegral_mul_const _ hm,
      lintegral_Ici_rpow_low hx₀ hq₂, ← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hq₂).le)]
    congr 1
    rw [div_mul_eq_mul_div, ← Real.rpow_natCast, ← Real.rpow_add hx₀,
      show q - 2 + ((2 : ℕ) : ℝ) = q by norm_num, div_eq_inv_mul]
  calc
    _ = ∫⁻ t, ∫⁻ x, A (t, x) ∂μ ∂ν := lintegral_congr fun t => (hright t).symm
    _ = ∫⁻ x, ∫⁻ t, A (t, x) ∂ν ∂μ :=
      lintegral_lintegral_swap (f := fun t x => A (t, x)) hA.aemeasurable
    _ = _ := by
      simp_rw [hleft]
      exact lintegral_const_mul _ ((hf.pow_const q).ennreal_ofReal)

end IsotropicDrift.Foundations.DeRham
