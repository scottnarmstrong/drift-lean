/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.RestrictedVolume
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Weighted square estimate for affine frequency dilation

This is the frequency-side estimate used for the skew-potential construction. After the physical
dilation in the homotopy integral, the input Fourier transform at frequency
`ξ` is sampled at `(1 + t)⁻¹ • ξ`. The two scale moments control the resulting
weighted composition operator by Cauchy–Schwarz and the dilation Jacobian.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem lintegral_sq_weighted {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w f : α → ℝ≥0∞} (hw : Measurable w) (hf : Measurable f) :
    (∫⁻ a, w a * f a ∂μ) ^ 2 ≤
      (∫⁻ a, w a ∂μ) * ∫⁻ a, w a * f a ^ 2 ∂μ := by
  let g : α → ℝ≥0∞ := fun a => w a ^ (1 / 2 : ℝ)
  let h : α → ℝ≥0∞ := fun a => (w a * f a ^ 2) ^ (1 / 2 : ℝ)
  have hg : Measurable g := hw.pow_const _
  have hh : Measurable h := (hw.mul (hf.pow_const _)).pow_const _
  have hsq (b : ℝ≥0∞) : (b ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = b := by
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hprod (a : α) : g a * h a = w a * f a := by
    simp only [g, h, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _
        (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (↑(2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hg.aemeasurable hh.aemeasurable
  have hbound := ENNReal.rpow_le_rpow hc (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num]
  simpa only [Pi.mul_apply, hprod, g, h, hsq,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] using hbound

private theorem lintegral_comp_inv_smul_vec {d : ℕ} (f : Vec d → ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ ξ, f (r⁻¹ • ξ)) = ENNReal.ofReal (r ^ d) * ∫⁻ ξ, f ξ := by
  let e : Vec d ≃ᵐ Vec d :=
    (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))).toMeasurableEquiv
  have hm := e.measurableEmbedding.lintegral_map (μ := volume) f
  change (∫⁻ ξ, f ξ ∂(Measure.map (fun ξ : Vec d => r⁻¹ • ξ) volume)) =
    ∫⁻ ξ, f (r⁻¹ • ξ) at hm
  rw [← hm, Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'), Module.finrank_fin_fun,
    inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hr.le d), lintegral_smul_measure, smul_eq_mul]

/-- Weighted composition by the affine ray's frequency dilation is
square-bounded when both the direct and the dilated scale masses are bounded.
The second mass is expressed in input frequency coordinates. -/
theorem lintegral_sq_dilated_scale_le {d : ℕ}
    {μ : Measure ℝ} [SFinite μ] {W : ℝ → Vec d → ℝ≥0∞}
    (hW : Measurable (Function.uncurry W)) {F : Vec d → ℝ≥0∞} (hF : Measurable F)
    (ht : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) {A B : ℝ≥0∞}
    (hA : ∀ ξ, (∫⁻ t, W t ξ ∂μ) ≤ A)
    (hB : ∀ ξ, (∫⁻ t, W t ((1 + t) • ξ) ∂μ) ≤ B) :
    (∫⁻ ξ : Vec d, (∫⁻ t, W t ξ * F ((1 + t)⁻¹ • ξ) ∂μ) ^ 2) ≤
      A * ENNReal.ofReal ((2 : ℝ) ^ d) * B * ∫⁻ ξ, F ξ ^ 2 := by
  let G : ℝ × Vec d → ℝ≥0∞ := fun p => W p.1 p.2 * F ((1 + p.1)⁻¹ • p.2) ^ 2
  let K : ℝ × Vec d → ℝ≥0∞ := fun p => W p.1 ((1 + p.1) • p.2) * F p.2 ^ 2
  have hG : Measurable G := by
    have hWd : Measurable (fun p : ℝ × Vec d => W p.1 p.2) := hW
    unfold G
    fun_prop
  have hK : Measurable K := by
    have hWd : Measurable (fun p : ℝ × Vec d => W p.1 ((1 + p.1) • p.2)) :=
      hW.comp (by fun_prop : Measurable (fun p : ℝ × Vec d => (p.1, (1 + p.1) • p.2)))
    unfold K
    fun_prop
  have hbound (ξ : Vec d) :
      (∫⁻ t, W t ξ * F ((1 + t)⁻¹ • ξ) ∂μ) ^ 2 ≤ A * ∫⁻ t, G (t, ξ) ∂μ := by
    have hm : Measurable (fun t => W t ξ) := by
      exact hW.comp (measurable_id.prodMk (measurable_const (a := ξ)))
    refine (lintegral_sq_weighted hm (hF.comp (by fun_prop))).trans ?_
    exact mul_le_mul_left (hA ξ) _
  have hscale : ∀ᵐ t ∂μ, (∫⁻ ξ, G (t, ξ)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ ξ, K (t, ξ) := ht.mono fun t ht' => by
    have hp : 0 < 1 + t := by linarith [ht'.1]
    have he (ξ : Vec d) : G (t, ξ) = K (t, (1 + t)⁻¹ • ξ) := by
      simp only [G, K, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    simp_rw [he]
    rw [lintegral_comp_inv_smul_vec (fun ξ => K (t, ξ)) hp]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ hp.le (by linarith [ht'.2]) _)) _
  calc
    _ ≤ ∫⁻ ξ, A * ∫⁻ t, G (t, ξ) ∂μ := lintegral_mono hbound
    _ = A * ∫⁻ t, ∫⁻ (ξ : Vec d), G (t, ξ) ∂volume ∂μ := by
      rw [lintegral_const_mul'' _ hG.aemeasurable.lintegral_prod_left',
        lintegral_lintegral_swap (f := fun ξ t => G (t, ξ)) hG.aemeasurable.prod_swap]
    _ ≤ A * (ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ t, ∫⁻ (ξ : Vec d), K (t, ξ) ∂volume ∂μ) := by
      rw [← lintegral_const_mul'' _ hK.aemeasurable.lintegral_prod_right']
      exact mul_le_mul_right (lintegral_mono_ae hscale) _
    _ = A * (ENNReal.ofReal ((2 : ℝ) ^ d) *
        ∫⁻ ξ, (∫⁻ t, W t ((1 + t) • ξ) ∂μ) * F ξ ^ 2) := by
      rw [lintegral_lintegral_swap (f := fun t ξ => K (t, ξ)) hK.aemeasurable]
      congr 2
      apply lintegral_congr
      intro ξ
      have hm : Measurable (fun t => W t ((1 + t) • ξ)) :=
        by
          have hh : Measurable (fun t : ℝ => (t, (1 + t) • ξ)) := by fun_prop
          exact hW.comp hh
      change (∫⁻ t, W t ((1 + t) • ξ) * F ξ ^ 2 ∂μ) = _
      exact lintegral_mul_const'' (F ξ ^ 2) hm.aemeasurable
    _ ≤ _ := by
      simp only [mul_assoc]
      refine mul_le_mul_right (mul_le_mul_right ?_ _) _
      rw [← lintegral_const_mul'' _ (hF.pow_const (2 : ℕ)).aemeasurable]
      exact lintegral_mono fun ξ => mul_le_mul_left (hB ξ) _

end IsotropicDrift.Foundations.DeRham
