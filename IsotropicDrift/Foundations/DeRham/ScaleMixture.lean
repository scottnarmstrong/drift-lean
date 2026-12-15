/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.FourierAffine
public import IsotropicDrift.Foundations.DeRham.SpectralScale
import IsotropicDrift.Foundations.DeRham.RayPairing
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Truncated affine convolution mixtures

The singular derivative in the skew-potential construction reduces at small scales to integrals of a
compact mean-zero profile against an affine dilation of the data. This
module proves the exact Fourier formula with absolute Fubini for positive
lower cutoffs.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The truncated mixture of compact profiles at scale `t`, evaluated after
dilation by `1 + t`. -/
@[expose] noncomputable def scaleMixture {d : ℕ} (ε : ℝ) (k f : Vec d → ℂ)
    (x : Vec d) : ℂ :=
  ∫ t in Ioc ε 1, (↑t⁻¹ : ℂ) * ∫ y, k y * f ((1 + t) • x - t • y)

private theorem integrable_scale_product {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {k f : Vec d → ℂ} (hk : Integrable k) (hkm : Measurable k)
    (hf : Integrable f) (hfm : Measurable f) :
    Integrable (fun p : (ℝ × Vec d) × Vec d => (↑p.1.1⁻¹ : ℂ) * k p.1.2 *
      f ((1 + p.1.1) • p.2 - p.1.1 • p.1.2))
      (((volume.restrict (Ioc ε 1)).prod volume).prod volume) := by
  let μ := (volume : Measure ℝ).restrict (Ioc ε 1)
  let F : (ℝ × Vec d) × Vec d → ℂ := fun p => (↑p.1.1⁻¹ : ℂ) * k p.1.2 *
    f ((1 + p.1.1) • p.2 - p.1.1 • p.1.2)
  have hFm : Measurable F := by dsimp only [F]; fun_prop
  have ht : ∀ᵐ p : ℝ × Vec d ∂μ.prod volume, p.1 ∈ Ioc ε 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).2
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => ae_of_all _ fun _ => h)
  apply (integrable_prod_iff hFm.aestronglyMeasurable).2
  constructor
  · filter_upwards [ht] with p hp
    have hr : 0 < 1 + p.1 := by linarith only [hε.trans hp.1]
    have ha : Integrable (fun x => f (x - p.1 • p.2)) := hf.comp_sub_right _
    exact ((integrable_comp_smul_iff volume _ hr.ne').2 ha).const_mul
      ((↑p.1⁻¹ : ℂ) * k p.2)
  · let B := ∫ z, ‖f z‖
    have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
    have hdom : Integrable (fun p : ℝ × Vec d => (ε⁻¹ * B) * (1 * ‖k p.2‖))
        (μ.prod volume) :=
      ((integrable_const (μ := μ) (1 : ℝ)).mul_prod hk.norm).const_mul _
    apply hdom.mono' hFm.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [ht] with p hp
    have hr : 0 < 1 + p.1 := by linarith only [hε.trans hp.1]
    have he : (∫ x : Vec d, ‖f ((1 + p.1) • x - p.1 • p.2)‖) =
        ((1 + p.1) ^ d)⁻¹ * B := by
      rw [Measure.integral_comp_smul_of_nonneg (hR := hr.le) volume
        (fun x : Vec d => ‖f (x - p.1 • p.2)‖) (1 + p.1), Module.finrank_fin_fun,
        smul_eq_mul, integral_sub_right_eq_self (fun z : Vec d => ‖f z‖) (p.1 • p.2)]
    dsimp only [F]
    simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hε.trans hp.1).le)]
    rw [integral_const_mul, he, one_mul]
    have hpow : ((1 + p.1) ^ d)⁻¹ ≤ 1 :=
      (inv_le_one₀ (pow_pos hr _)).2 (one_le_pow₀ (by linarith only [hε.trans hp.1]))
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hε.trans hp.1).le) (norm_nonneg _))
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) hB))]
    calc
      _ ≤ ε⁻¹ * ‖k p.2‖ * (1 * B) := by
        gcongr
        exact hp.1.le
      _ = _ := by ring

private theorem measurable_scale_integrand {d : ℕ} {k f : Vec d → ℂ}
    (hk : Measurable k) (hf : Measurable f) :
    Measurable (fun p : Vec d × (ℝ × Vec d) => (↑p.2.1⁻¹ : ℂ) * k p.2.2 *
      f ((1 + p.2.1) • p.1 - p.2.1 • p.2.2)) := by
  fun_prop

/-- A positive truncation maps integrable Borel data to an integrable function. -/
theorem integrable_scaleMixture {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {k f : Vec d → ℂ} (hk : Integrable k) (hkm : Measurable k)
    (hf : Integrable f) (hfm : Measurable f) :
    Integrable (scaleMixture ε k f) := by
  have h := (integrable_scale_product hε hk hkm hf hfm).swap
  apply h.integral_prod_left.congr
  filter_upwards [h.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  change (∫ t in Ioc ε 1, ∫ y, (↑t⁻¹ : ℂ) * k y *
    f ((1 + t) • x - t • y)) = scaleMixture ε k f x
  simp only [scaleMixture, mul_assoc, integral_const_mul]

/-- The positive-cutoff mixture is Borel measurable for Borel profiles. -/
theorem measurable_scaleMixture {d : ℕ} {ε : ℝ} {k f : Vec d → ℂ}
    (hk : Measurable k) (hf : Measurable f) :
    Measurable (scaleMixture ε k f) := by
  have hm := measurable_scale_integrand hk hf
  have h₂ : Measurable (fun p : Vec d × ℝ => ∫ y,
      (↑p.2⁻¹ : ℂ) * k y * f ((1 + p.2) • p.1 - p.2 • y)) := by
    have hm' : Measurable (fun p : (Vec d × ℝ) × Vec d =>
        (↑p.1.2⁻¹ : ℂ) * k p.2 * f ((1 + p.1.2) • p.1.1 - p.1.2 • p.2)) :=
      hm.comp MeasurableEquiv.prodAssoc.measurable
    exact hm'.stronglyMeasurable.integral_prod_right'.measurable
  have h₁ := (h₂.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioc ε 1))).measurable
  change Measurable (fun x : Vec d => ∫ t in Ioc ε 1,
    (↑t⁻¹ : ℂ) * ∫ y, k y * f ((1 + t) • x - t • y))
  simpa only [mul_assoc, integral_const_mul] using h₁

/-- Fourier transformation of the mixture gives the precise dilated
multiplier integral on which the scale moment estimate acts. -/
theorem nativeFourier_scaleMixture {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {k f : Vec d → ℂ} (hk : Integrable k) (hkm : Measurable k)
    (hf : Integrable f) (hfm : Measurable f) (ξ : Vec d) :
    nativeFourier (scaleMixture ε k f) ξ =
      spectralScaleMixture ε (nativeFourier k) (nativeFourier f) ξ := by
  let μ := (volume : Measure ℝ).restrict (Ioc ε 1)
  let A : ℝ → Vec d → Vec d → ℂ := fun t y x =>
    nativePhase x ξ * ((↑t⁻¹ : ℂ) * k y * f ((1 + t) • x - t • y))
  have hM : Measurable (fun p : (ℝ × Vec d) × Vec d => A p.1.1 p.1.2 p.2) := by
    have hm := measurable_scale_integrand hkm hfm
    exact ((continuous_nativePhase_left ξ).measurable.comp measurable_snd).mul
      (hm.comp measurable_swap)
  have hA : Integrable (fun p : (ℝ × Vec d) × Vec d => A p.1.1 p.1.2 p.2)
      ((μ.prod volume).prod volume) := by
    apply (integrable_scale_product hε hk hkm hf hfm).mono hM.aestronglyMeasurable
    filter_upwards [] with p
    simp only [A, norm_mul, norm_nativePhase, one_mul, le_refl]
  rw [nativeFourier_eq_integral_phase]
  calc
    _ = ∫ x, ∫ t in Ioc ε 1, ∫ y, A t y x := by
      simp only [scaleMixture, ← integral_const_mul, A, mul_assoc]
    _ = ∫ t in Ioc ε 1, ∫ y, ∫ x, A t y x := integral_triple_rotate hA
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have hr : 0 < 1 + t := by linarith only [hε.trans ht.1]
      have hpoint (y : Vec d) :
          (∫ x, A t y x) =
            (↑t⁻¹ : ℂ) * (↑(((1 + t) ^ d)⁻¹) : ℂ) *
              (nativePhase y ((t * (1 + t)⁻¹) • ξ) * k y) *
                nativeFourier f ((1 + t)⁻¹ • ξ) := by
        have he (x : Vec d) : A t y x = ((↑t⁻¹ : ℂ) * k y) *
            (nativePhase x ξ * f ((1 + t) • x - t • y)) := by
          dsimp only [A]
          ring
        simp_rw [he]
        rw [integral_const_mul, integral_phase_mul_affine _ _ _ hr,
          nativePhase_smul_left_eq_smul_right, smul_smul]
        ring
      simp_rw [hpoint]
      rw [integral_mul_const, integral_const_mul, ← nativeFourier_eq_integral_phase]
      push_cast
      ring

end IsotropicDrift.Foundations.DeRham
