/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.ScaleMixture
public import IsotropicDrift.Foundations.DeRham.NativePlancherel
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Uniform (L^2) estimate for the truncated cancelled mixture

The Fourier-side scale moments and Plancherel control the physical-space
mixture independently of its positive lower truncation. This is an analytic
input for the singular derivative estimate.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem memLp_scaleMixture_two_of_bounded {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {k f : Vec d → ℂ} (hk : Integrable k) (hkm : Measurable k)
    (hf : Integrable f) (hfm : Measurable f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    MemLp (scaleMixture ε k f) 2 volume := by
  let μ := (volume : Measure ℝ).restrict (Ioc ε 1)
  let M := ε⁻¹ * (B * ∫ y, ‖k y‖)
  have hv (x : Vec d) (t : ℝ) :
      ‖∫ y, k y * f ((1 + t) • x - t • y)‖ ≤ B * ∫ y, ‖k y‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hk.norm.const_mul B)
      (ae_of_all _ fun y => by
        change ‖k y * f ((1 + t) • x - t • y)‖ ≤ B * ‖k y‖
        rw [norm_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
  have hS (x : Vec d) : ‖scaleMixture ε k f x‖ ≤ μ.real univ * M := by
    rw [mul_comm]
    change ‖∫ (t : ℝ), (↑t⁻¹ : ℂ) * (∫ (y : Vec d), k y * f ((1 + t) • x - t • y)) ∂μ‖ ≤ M * μ.real univ
    apply norm_integral_le_of_norm_le_const
    filter_upwards [show ∀ᵐ t ∂μ, t ∈ Ioc ε 1 from ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hε.trans ht.1).le)]
    exact mul_le_mul (inv_anti₀ hε ht.1.le) (hv x t) (norm_nonneg _)
      (inv_nonneg.mpr hε.le)
  have hSi := integrable_scaleMixture hε hk hkm hf hfm
  apply (memLp_two_iff_integrable_sq_norm hSi.aestronglyMeasurable).2
  refine (hSi.norm.const_mul (μ.real univ * M)).mono'
    (hSi.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right (hS x) (norm_nonneg _)

/-- A compact smooth mean-zero profile has a truncation-independent (L^2)
bound on compact smooth data. The left side is the square of the native
(L^2) norm. -/
theorem exists_uniform_eLpNorm_sq_scaleMixture_le {d : ℕ} {k : Vec d → ℂ}
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k) (hkzero : ∫ x, k x = 0) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ {f : Vec d → ℂ},
      ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → ∀ {ε : ℝ}, 0 < ε →
        eLpNorm (scaleMixture ε k f) 2 volume ^ 2 ≤ A * eLpNorm f 2 volume ^ 2 := by
  obtain ⟨C, hC, henv⟩ := exists_nativeFourier_envelope hk hkc hkzero
  let A := ENNReal.ofReal (4 * C) * ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal (2 * C)
  have hA : A < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  refine ⟨A, hA, ?_⟩
  intro f hf hfc ε hε
  have hki : Integrable k volume := hk.continuous.integrable_of_hasCompactSupport hkc
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hkm := hk.continuous.measurable
  have hfm := hf.continuous.measurable
  have hSi := integrable_scaleMixture hε hki hkm hfi hfm
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hS₂ := memLp_scaleMixture_two_of_bounded hε hki hkm hfi hfm hB
  have hf₂ := hf.continuous.memLp_of_hasCompactSupport hfc (p := 2) (μ := volume)
  have hF₂ := memLp_nativeFourier_two_of_contDiff hf hfc
  have hSm : AEStronglyMeasurable (nativeFourier (scaleMixture ε k f)) volume := (continuous_nativeFourier hSi).aestronglyMeasurable
  have hmain : (∫⁻ ξ, ‖nativeFourier (scaleMixture ε k f) ξ‖ₑ ^ 2) ≤
      A * ∫⁻ ξ, ‖nativeFourier f ξ‖ₑ ^ 2 := by
    simp_rw [nativeFourier_scaleMixture hε hki hkm hfi hfm]
    exact lintegral_sq_spectralScaleMixture_le hε.le hC.le
      (continuous_nativeFourier hki).measurable (continuous_nativeFourier hfi).measurable henv
  rw [← eLpNorm_two_sq_eq hSm, ← eLpNorm_two_sq_eq hF₂.aestronglyMeasurable] at hmain
  have hSF₂ : MemLp (nativeFourier (scaleMixture ε k f)) 2 volume := by
    have hlt := hmain.trans_lt (ENNReal.mul_lt_top hA (ENNReal.pow_lt_top hF₂.eLpNorm_lt_top))
    exact (ENNReal.pow_lt_top_iff.mp hlt).resolve_right (by norm_num)
  rw [eLpNorm_nativeFourier_eq_of_integrable hSi hS₂ hSF₂,
    eLpNorm_nativeFourier_eq_of_integrable hfi hf₂ hF₂] at hmain
  exact hmain

end IsotropicDrift.Foundations.DeRham
