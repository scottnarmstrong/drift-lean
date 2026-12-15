/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.FrequencySchur
public import IsotropicDrift.Foundations.DeRham.FourierEnvelope

/-!
# Fourier-side L² estimate for a cancelled scale integral

The moment estimate applies to the frequency transform of the truncated
scale mixture in the cancellation argument. Its constant is independent
of the lower cutoff in the scale variable.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem min_mul_inv_le_two_mul_min {r a : ℝ} (hr : 0 ≤ r)
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) :
    min (a * r) (a * r)⁻¹ ≤ 2 * min r r⁻¹ := by
  have ha₀ : 0 < a := by linarith only [ha]
  rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ))]
  apply le_min
  · exact (min_le_left _ _).trans
      (mul_le_mul_of_nonneg_right (ha'.trans (by norm_num)) hr)
  · rw [mul_inv]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
      ((inv_le_comm₀ ha₀ (by norm_num : 0 < (2 : ℝ))).2 (by simpa only [one_div] using ha))
      (inv_nonneg.mpr hr))

/-- The exact spectral integral for a superposition of dilated convolution
operators, with the volume factor of the output frequency dilation. -/
@[expose] noncomputable def spectralScaleMixture {d : ℕ} (ε : ℝ)
    (m f : Vec d → ℂ) (ξ : Vec d) : ℂ :=
  ∫ t in Ioc ε 1, (↑(t⁻¹ * ((1 + t) ^ d)⁻¹) : ℂ) *
    m ((t * (1 + t)⁻¹) • ξ) * f ((1 + t)⁻¹ • ξ)

/-- The Fourier-side square bound for a multiplier with a first-order zero
and inverse-linear decay. The cutoff may be zero. -/
theorem lintegral_sq_spectralScaleMixture_le {d : ℕ} {ε C : ℝ} (hε : 0 ≤ ε)
    (hC : 0 ≤ C) {m f : Vec d → ℂ} (hm : Measurable m) (hf : Measurable f)
    (henv : ∀ ξ, ‖m ξ‖ ≤ C * min (vecEuclideanNorm ξ) (vecEuclideanNorm ξ)⁻¹) :
    (∫⁻ ξ, ‖spectralScaleMixture ε m f ξ‖ₑ ^ 2) ≤
      ENNReal.ofReal (4 * C) * ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal (2 * C) *
        ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Ioc ε 1)
  let W : ℝ → Vec d → ℝ≥0∞ := fun t ξ =>
    ENNReal.ofReal t⁻¹ * ‖m ((t * (1 + t)⁻¹) • ξ)‖ₑ
  let F : Vec d → ℝ≥0∞ := fun ξ => ‖f ξ‖ₑ
  have hW : Measurable (Function.uncurry W) := by
    change Measurable (fun p : ℝ × Vec d =>
      ENNReal.ofReal p.1⁻¹ * ‖m ((p.1 * (1 + p.1)⁻¹) • p.2)‖ₑ)
    fun_prop
  have hF : Measurable F := hf.enorm
  have ht : ∀ᵐ t ∂μ, t ∈ Ioc ε 1 := ae_restrict_mem measurableSet_Ioc
  have ht' : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1 := ht.mono fun _ h => ⟨hε.trans h.1.le, h.2⟩
  have hen (A : ℝ) (hA : 0 ≤ A) (ξ : Vec d) :
      (∫⁻ t, ENNReal.ofReal A *
        ENNReal.ofReal (t⁻¹ * min (t * vecEuclideanNorm ξ) (t * vecEuclideanNorm ξ)⁻¹) ∂μ) ≤
          ENNReal.ofReal (2 * A) := by
    let g : ℝ → ℝ≥0∞ := fun t =>
      ENNReal.ofReal (t⁻¹ * min (t * vecEuclideanNorm ξ) (t * vecEuclideanNorm ξ)⁻¹)
    have hg : Measurable g := by dsimp only [g]; fun_prop
    change (∫⁻ t, ENNReal.ofReal A * g t ∂μ) ≤ _
    rw [lintegral_const_mul'' _ hg.aemeasurable, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (ENNReal.ofReal 2)]
    apply mul_le_mul_right
    have hsub : Ioc ε 1 ⊆ Ioi (0 : ℝ) := fun _ h => hε.trans_lt h.1
    have hle : (∫⁻ t, g t ∂μ) ≤ ∫⁻ t in Ioi (0 : ℝ), g t :=
      lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    exact hle.trans (by simpa only [ENNReal.ofReal_ofNat] using
      lintegral_scale_envelope_le_two (vecEuclideanNorm_nonneg ξ))
  have hA (ξ : Vec d) : (∫⁻ t, W t ξ ∂μ) ≤ ENNReal.ofReal (4 * C) := by
    refine (lintegral_mono_ae (ht.mono fun t ht => ?_)).trans
      ((hen (2 * C) (by positivity) ξ).trans_eq (congrArg ENNReal.ofReal (by ring)))
    have ht₀ : 0 < t := hε.trans_lt ht.1
    have ha : 1 / 2 ≤ (1 + t)⁻¹ := by
      rw [one_div]
      exact (inv_le_inv₀ (by norm_num) (by positivity)).2 (by linarith only [ht.2])
    have ha' : (1 + t)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (by linarith only [ht₀])
    have hnorm : vecEuclideanNorm ((t * (1 + t)⁻¹) • ξ) =
        (1 + t)⁻¹ * (t * vecEuclideanNorm ξ) := by
      rw [vecEuclideanNorm_smul, abs_of_nonneg (by positivity)]
      ring
    have henv' := henv ((t * (1 + t)⁻¹) • ξ)
    rw [hnorm] at henv'
    have hk := henv'.trans (mul_le_mul_of_nonneg_left
      (min_mul_inv_le_two_mul_min (mul_nonneg ht₀.le (vecEuclideanNorm_nonneg ξ)) ha ha') hC)
    dsimp only [W]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (show 0 ≤ 2 * C by positivity),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ht₀.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [show 2 * C * (t⁻¹ * min (t * vecEuclideanNorm ξ) (t * vecEuclideanNorm ξ)⁻¹) =
      t⁻¹ * (C * (2 * min (t * vecEuclideanNorm ξ) (t * vecEuclideanNorm ξ)⁻¹)) by ring]
    exact mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr ht₀.le)
  have hB (ξ : Vec d) : (∫⁻ t, W t ((1 + t) • ξ) ∂μ) ≤ ENNReal.ofReal (2 * C) := by
    refine (lintegral_mono_ae (ht.mono fun t ht => ?_)).trans (hen C hC ξ)
    have ht₀ : 0 < t := hε.trans_lt ht.1
    have hnt : 1 + t ≠ 0 := (show 0 < 1 + t by positivity).ne'
    have hxi : (t * (1 + t)⁻¹) • ((1 + t) • ξ) = t • ξ := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hnt, mul_one]
    have henv' := henv (t • ξ)
    rw [vecEuclideanNorm_smul, abs_of_pos ht₀] at henv'
    dsimp only [W]
    rw [hxi, ← ofReal_norm, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht₀.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left henv' (inv_nonneg.mpr ht₀.le)
  refine (lintegral_mono fun ξ => pow_le_pow_left' ?_ 2).trans
    (lintegral_sq_dilated_scale_le hW hF ht' hA hB)
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae (ht.mono fun t ht => ?_))
  have ht₀ : 0 < t := hε.trans_lt ht.1
  have hd : ((1 + t) ^ d)⁻¹ ≤ 1 := by
    exact (inv_le_one₀ (by positivity)).2 (one_le_pow₀ (by linarith only [ht₀]))
  dsimp only [W, F]
  simp only [enorm_mul, mul_assoc]
  have hc : ‖(↑(t⁻¹ * ((1 + t) ^ d)⁻¹) : ℂ)‖ₑ = ENNReal.ofReal (t⁻¹ * ((1 + t) ^ d)⁻¹) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr ht₀.le)).trans_eq (mul_one _))) _

end IsotropicDrift.Foundations.DeRham
