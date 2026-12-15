/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.ScaleKernelBounds
public import IsotropicDrift.Foundations.DeRham.ScaleMixtureL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The scale mixture as a spatial integral operator

The real kernel for the skew-potential construction represents the affine mixture of the Fourier
estimate. Positive truncation makes the kernel bounded, which permits
absolute Fubini on (L^1) data.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The spatial affine scale kernel is jointly measurable. -/
theorem measurable_affineScaleKernel {d : ℕ} {ε : ℝ} {k : Vec d → ℝ}
    (hk : Measurable k) :
    Measurable (fun p : Vec d × Vec d => affineScaleKernel ε k p.1 p.2) := by
  have h : Measurable (fun q : (Vec d × Vec d) × ℝ =>
      q.2⁻¹ ^ (d + 1) * k (q.1.1 + q.2⁻¹ • (q.1.1 - q.1.2))) := by
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioc ε 1))).measurable

/-- A fixed positive truncation gives a globally bounded measurable kernel. -/
theorem abs_affineScaleKernel_le {d : ℕ} {ε B : ℝ} (hε : 0 < ε) {k : Vec d → ℝ}
    (hB : 0 ≤ B) (hk : ∀ y, |k y| ≤ B) (x z : Vec d) :
    |affineScaleKernel ε k x z| ≤ ε⁻¹ ^ (d + 1) * B := by
  let μ := (volume : Measure ℝ).restrict (Ioc ε 1)
  have hb : μ.real univ ≤ 1 := by
    simp only [μ, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal' ]
    exact max_le (by linarith only [hε]) zero_le_one
  have he : 0 ≤ ε⁻¹ ^ (d + 1) * B := mul_nonneg (by positivity) hB
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun t => t⁻¹ ^ (d + 1) * k (x + t⁻¹ • (x - z)))
    (C := ε⁻¹ ^ (d + 1) * B) (by
      filter_upwards [show ∀ᵐ t ∂μ, t ∈ Ioc ε 1 from ae_restrict_mem measurableSet_Ioc] with t ht
      have ht₀ := hε.trans ht.1
      change ‖t⁻¹ ^ (d + 1) * k (x + t⁻¹ • (x - z))‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr ht₀.le) (inv_anti₀ hε ht.1.le) _)
        (hk _) (abs_nonneg _) (by positivity))
  rw [Real.norm_eq_abs] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hb he).trans_eq (mul_one _))

private theorem integrable_affineScale_section {d : ℕ} {ε B : ℝ} (hε : 0 < ε)
    {k f : Vec d → ℝ} (hkm : Measurable k) (hfm : Measurable f)
    (_hB : 0 ≤ B) (hk : ∀ y, |k y| ≤ B) (hf : Integrable f) (x : Vec d) :
    Integrable (fun p : ℝ × Vec d => p.1⁻¹ ^ (d + 1) *
      k (x + p.1⁻¹ • (x - p.2)) * f p.2) ((volume.restrict (Ioc ε 1)).prod volume) := by
  let μ := (volume : Measure ℝ).restrict (Ioc ε 1)
  have hdom := ((integrable_const (μ := μ) (1 : ℝ)).mul_prod hf.norm).const_mul
    (ε⁻¹ ^ (d + 1) * B)
  have hm : Measurable (fun p : ℝ × Vec d => p.1⁻¹ ^ (d + 1) *
      k (x + p.1⁻¹ • (x - p.2)) * f p.2) := by fun_prop
  apply hdom.mono' hm.aestronglyMeasurable
  have ht : ∀ᵐ p : ℝ × Vec d ∂(μ.prod volume), p.1 ∈ Ioc ε 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).2
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => ae_of_all _ fun _ => h)
  filter_upwards [ht] with p hp
  have hp₀ := hε.trans hp.1
  simp only [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ p.1⁻¹ ^ (d + 1)), one_mul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hp₀.le) (inv_anti₀ hε hp.1.le) _)
      (hk _) (abs_nonneg _) (by positivity)) (abs_nonneg _)

/-- The spatial kernel operator is the real affine scale mixture. -/
theorem integral_affineScaleKernel_mul_eq {d : ℕ} {ε B : ℝ} (hε : 0 < ε)
    {k f : Vec d → ℝ} (hkm : Measurable k) (hfm : Measurable f)
    (hB : 0 ≤ B) (hk : ∀ y, |k y| ≤ B) (hf : Integrable f) (x : Vec d) :
    (∫ z, affineScaleKernel ε k x z * f z) =
      ∫ t in Ioc ε 1, t⁻¹ * ∫ y, k y * f ((1 + t) • x - t • y) := by
  simp_rw [affineScaleKernel, ← integral_mul_const]
  rw [integral_integral_swap
    (f := fun z t => t⁻¹ ^ (d + 1) * k (x + t⁻¹ • (x - z)) * f z)
    (integrable_affineScale_section hε hkm hfm hB hk hf x).swap]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht₀ := hε.trans ht.1
  simp only [mul_assoc, integral_const_mul]
  rw [integral_profile_source_change k f x (inv_pos.mpr ht₀)]
  simp only [inv_pow, inv_inv, ← mul_assoc]
  have h : (t ^ (d + 1))⁻¹ * t ^ d = t⁻¹ := by
    rw [pow_succ, mul_inv, mul_right_comm, inv_mul_cancel₀ (pow_pos ht₀ d).ne', one_mul]
  rw [h]

/-- The real spatial kernel operator has the uniform quadratic estimate on
smooth compactly supported data if the smooth profile has zero integral. -/
theorem exists_uniform_eLpNorm_sq_affineScaleKernel_le {d : ℕ} {k : Vec d → ℝ}
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k) (hkzero : ∫ x, k x = 0) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ {f : Vec d → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → ∀ {ε : ℝ}, 0 < ε →
        eLpNorm (fun x => ∫ z, affineScaleKernel ε k x z * f z) 2 volume ^ 2 ≤
          A * eLpNorm f 2 volume ^ 2 := by
  let kℂ : Vec d → ℂ := fun x => (k x : ℂ)
  have hkℂ : ContDiff ℝ (⊤ : ℕ∞) kℂ := Complex.ofRealCLM.contDiff.comp hk
  have hkcℂ : HasCompactSupport kℂ := hkc.comp_left (g := Complex.ofRealCLM) rfl
  have hkzeroℂ : ∫ x, kℂ x = 0 := by
    rw [show (∫ x, kℂ x) = (↑(∫ x, k x) : ℂ) from
      Complex.ofRealLI.integral_comp_comm k, hkzero, Complex.ofReal_zero]
  obtain ⟨A, hA, h⟩ := exists_uniform_eLpNorm_sq_scaleMixture_le hkℂ hkcℂ hkzeroℂ
  refine ⟨A, hA, ?_⟩
  intro f hf hfc ε hε
  let fℂ : Vec d → ℂ := fun x => (f x : ℂ)
  have hfℂ : ContDiff ℝ (⊤ : ℕ∞) fℂ := Complex.ofRealCLM.contDiff.comp hf
  have hfcℂ : HasCompactSupport fℂ := hfc.comp_left (g := Complex.ofRealCLM) rfl
  have hmain := h hfℂ hfcℂ hε
  obtain ⟨B, hB⟩ := hk.continuous.bounded_above_of_compact_support hkc
  have hB₀ := (norm_nonneg _).trans (hB (0 : Vec d))
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have he (x : Vec d) : scaleMixture ε kℂ fℂ x =
      (↑(∫ z, affineScaleKernel ε k x z * f z) : ℂ) := by
    rw [integral_affineScaleKernel_mul_eq hε hk.continuous.measurable hf.continuous.measurable hB₀
      (fun y => by simpa only [Real.norm_eq_abs] using hB y) hfi x]
    simp only [scaleMixture, kℂ, fℂ, ← Complex.ofReal_mul]
    simp_rw [show ∀ g : Vec d → ℝ, (∫ y, (g y : ℂ)) = (↑(∫ y, g y) : ℂ) from
      fun g => Complex.ofRealLI.integral_comp_comm g,
      ← Complex.ofReal_mul]
    exact Complex.ofRealLI.integral_comp_comm _
  have hS : scaleMixture ε kℂ fℂ =
      fun x => (↑(∫ z, affineScaleKernel ε k x z * f z) : ℂ) := funext he
  rw [hS] at hmain
  have hFm : Measurable (fun x => ∫ z, affineScaleKernel ε k x z * f z) := by
    have hm : Measurable (fun p : Vec d × Vec d => affineScaleKernel ε k p.1 p.2 * f p.2) :=
      (measurable_affineScaleKernel hk.continuous.measurable).mul
        (hf.continuous.measurable.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hnorm {g : Vec d → ℝ} (hg : Measurable g) :
      eLpNorm (fun x => (g x : ℂ)) 2 volume = eLpNorm g 2 volume :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      hg.aestronglyMeasurable (ae_of_all _ fun x => Complex.norm_real _)
  rw [hnorm hFm, show eLpNorm fℂ 2 volume = eLpNorm f 2 volume from
    hnorm hf.continuous.measurable] at hmain
  exact hmain

end IsotropicDrift.Foundations.DeRham
