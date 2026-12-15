/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.KernelWeakType
public import IsotropicDrift.Foundations.DeRham.SplitDistribution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Strong estimates below exponent two for bounded truncations

Apply the weak (L^1) bound to the input above each height and the
quadratic estimate to the remaining input. Integrating the resulting
split distribution gives the strong (L^q) estimate for the skew-potential construction.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Weak (L^1) and strong (L^2) estimates on a fixed input region
give the strong estimate at all intermediate exponents. -/
theorem eLpNorm_kernelIntegral_le_of_weak_and_two {d : ℕ}
    {K : Vec d → Vec d → ℝ} (hK : Measurable (Function.uncurry K))
    {B : ℝ} (hB : ∀ x y, |K x y| ≤ B) {U V : Set (Vec d)}
    (W L : ℝ≥0∞)
    (hW : ∀ {f : Vec d → ℝ}, Integrable f → (∀ x ∉ U, f x = 0) →
      ∀ {t : ℝ}, 0 < t →
      (volume.restrict V) {x | t < |kernelIntegral K f x|} ≤
        W * ENNReal.ofReal t⁻¹ * ∫⁻ x, ‖f x‖ₑ)
    (hL : ∀ {f : Vec d → ℝ}, Integrable f → (∀ x ∉ U, f x = 0) →
      (∫⁻ x in V, ‖kernelIntegral K f x‖ₑ ^ 2) ≤ L * ∫⁻ x, ‖f x‖ₑ ^ 2)
    {q : ℝ} (hq : 1 < q) (hq₂ : q < 2) {f : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hfU : ∀ x ∉ U, f x = 0) :
    eLpNorm (kernelIntegral K f) (ENNReal.ofReal q) (volume.restrict V) ≤
      (ENNReal.ofReal q * (2 * W * ENNReal.ofReal (q - 1)⁻¹ +
        4 * L * ENNReal.ofReal (2 - q)⁻¹)) ^ (1 / q) *
        eLpNorm f (ENNReal.ofReal q) volume := by
  let ν := (volume : Measure (Vec d)).restrict V
  let G := fun x => |kernelIntegral K f x|
  let F := fun x => |f x|
  have hF : Measurable F := continuous_abs.measurable.comp hfm
  have hG : Measurable G := continuous_abs.measurable.comp
    (measurable_kernelIntegral_of_integrable hK hf)
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hsplit (t : ℝ) (ht : 0 < t) :
      ν {x | t < G x} ≤
        2 * W * ENNReal.ofReal t⁻¹ * (∫⁻ x in {x | t < F x}, ENNReal.ofReal (F x)) +
        4 * L * ENNReal.ofReal (t ^ 2)⁻¹ * (∫⁻ x in {x | F x ≤ t}, ENNReal.ofReal (F x ^ 2)) := by
    let H := {x | t < F x}
    let S := {x | F x ≤ t}
    let fH := H.indicator f
    let fS := S.indicator f
    have hHm : MeasurableSet H := measurableSet_lt measurable_const hF
    have hSm : MeasurableSet S := measurableSet_le hF measurable_const
    have hiH : Integrable fH := hf.indicator hHm
    have hiS : Integrable fS := hf.indicator hSm
    have hH0 : ∀ x ∉ U, fH x = 0 := fun x hx => by simp only [fH, indicator, hfU x hx, ite_self]
    have hS0 : ∀ x ∉ U, fS x = 0 := fun x hx => by simp only [fS, indicator, hfU x hx, ite_self]
    have hfs : f = fun x => fH x + fS x := by
      funext x
      by_cases hx : t < F x
      · have hn : x ∉ S := not_le.mpr hx
        simp only [fH, fS, indicator_of_mem (show x ∈ H from hx), indicator_of_notMem hn, add_zero]
      · have hp : x ∈ S := le_of_not_gt hx
        simp only [fH, fS, indicator_of_mem hp, indicator_of_notMem (show x ∉ H from hx), zero_add]
    have hGsum (x : Vec d) : kernelIntegral K f x =
        kernelIntegral K fH x + kernelIntegral K fS x := by
      calc
        _ = kernelIntegral K (fun y => fH y + fS y) x :=
          congrArg (fun u => kernelIntegral K u x) hfs
        _ = _ := kernelIntegral_add hK hB hiH hiS x
    let a := ENNReal.ofReal (t / 2)
    have ht₂ : 0 < t / 2 := by positivity
    have ha₀ : a ≠ 0 := (ENNReal.ofReal_pos.mpr ht₂).ne'
    have haT : a ≠ ⊤ := ENNReal.ofReal_ne_top
    let U₁ := {x | t / 2 < |kernelIntegral K fH x|}
    let U₂ := {x | a ^ 2 < ‖kernelIntegral K fS x‖ₑ ^ 2}
    have hsub : {x | t < G x} ⊆ U₁ ∪ U₂ := by
      intro x hx
      by_cases h₁ : x ∈ U₁
      · exact Or.inl h₁
      · have h₁' : |kernelIntegral K fH x| ≤ t / 2 := le_of_not_gt h₁
        have hx' : t < |kernelIntegral K f x| := hx
        rw [hGsum x] at hx'
        have ht' : t / 2 < |kernelIntegral K fS x| := by
          linarith only [h₁', hx', abs_add_le (kernelIntegral K fH x) (kernelIntegral K fS x)]
        right
        change ENNReal.ofReal (t / 2) ^ 2 < ‖kernelIntegral K fS x‖ₑ ^ 2
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow ht₂.le,
          ← ENNReal.ofReal_pow (abs_nonneg _)]
        exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos (ht₂.trans ht'))).2
          (pow_lt_pow_left₀ ht' ht₂.le two_ne_zero)
    have hHmass : (∫⁻ x, ‖fH x‖ₑ) = ∫⁻ x in H, ENNReal.ofReal (F x) := by
      rw [← lintegral_indicator hHm]
      apply lintegral_congr
      intro x
      change ‖H.indicator f x‖ₑ = H.indicator (fun x => ENNReal.ofReal (F x)) x
      by_cases hx : x ∈ H
      · rw [indicator_of_mem hx, indicator_of_mem hx, Real.enorm_eq_ofReal_abs]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, enorm_zero]
    have hSmass : (∫⁻ x, ‖fS x‖ₑ ^ 2) = ∫⁻ x in S, ENNReal.ofReal (F x ^ 2) := by
      rw [← lintegral_indicator hSm]
      apply lintegral_congr
      intro x
      change ‖S.indicator f x‖ₑ ^ 2 = S.indicator (fun x => ENNReal.ofReal (F x ^ 2)) x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, indicator_of_mem hx, Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_pow (abs_nonneg _)]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, enorm_zero, zero_pow two_ne_zero]
    have hdH : ν U₁ ≤ 2 * W * ENNReal.ofReal t⁻¹ * ∫⁻ x in H, ENNReal.ofReal (F x) := by
      refine (hW hiH hH0 ht₂).trans_eq ?_
      rw [hHmass, inv_div, div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ENNReal.ofReal_ofNat]
      let m := ∫⁻ x in H, ENNReal.ofReal (F x)
      change W * (2 * ENNReal.ofReal t⁻¹) * m = 2 * W * ENNReal.ofReal t⁻¹ * m
      ac_rfl
    have hdS : ν U₂ ≤ 4 * L * ENNReal.ofReal (t ^ 2)⁻¹ *
        ∫⁻ x in S, ENNReal.ofReal (F x ^ 2) := by
      have hm : Measurable (kernelIntegral K fS) := measurable_kernelIntegral_of_integrable hK hiS
      refine (measure_lt_le_mul_lintegral ν (hm.enorm.pow_const (2 : ℕ)).aemeasurable
        (pow_ne_zero 2 ha₀) (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr haT)).ne).trans ?_
      have hmass := hL hiS hS0
      rw [hSmass] at hmass
      refine (mul_le_mul_right hmass _).trans_eq ?_
      have ha : (a ^ 2)⁻¹ = 4 * ENNReal.ofReal (t ^ 2)⁻¹ := by
        change (ENNReal.ofReal (t / 2) ^ 2)⁻¹ = _
        rw [← ENNReal.ofReal_pow ht₂.le, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos ht₂),
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
        congr 1
        field_simp
        ring
      rw [ha]
      ac_rfl
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hdH hdS))
  have hmom := lintegral_rpow_le_of_split_distribution volume ν hF hG (fun _ => abs_nonneg _)
    (fun _ => abs_nonneg _) hq hq₂ (2 * W) (4 * L) hsplit
  have hformula {μ : Measure (Vec d)} {u : Vec d → ℝ} (hum : Measurable u) :
      eLpNorm u (ENNReal.ofReal q) μ =
        (∫⁻ x, ENNReal.ofReal (|u x| ^ q) ∂μ) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq₀).ne'
      ENNReal.ofReal_ne_top hum.aestronglyMeasurable, ENNReal.toReal_ofReal hq₀.le]
    simp_rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq₀.le]
  rw [hformula (measurable_kernelIntegral_of_integrable hK hf), hformula hfm]
  exact (ENNReal.rpow_le_rpow hmom (one_div_nonneg.mpr hq₀.le)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq₀.le))

end IsotropicDrift.Foundations.DeRham
