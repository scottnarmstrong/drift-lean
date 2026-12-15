/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineFourierBounds

/-!
# Second-half Fourier derivative bound

On the second half of the segment, the differentiated
Fourier factor can be put entirely on the smooth centre density
because its frequency dilation is bounded below.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem enorm_affineFourier_integrand_secondHalf_le {d : ℕ}
    {f θ : Vec d → ℝ} (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (i : Fin d) (ξ : Vec d) {s a : ℝ} (hs₂ : 1 / 2 ≤ s) (ha : |a| ≤ 1) :
    ‖(((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I) *
      ((a : ℂ) * (affineFourier f ((1 - s) • ξ) * affineFourier θ (s • ξ)))‖ₑ ≤
      (2 * ENNReal.ofReal (∫ x, ‖f x‖)) *
        ‖affineFourier (fun x => classicalGradient θ x i) (s • ξ)‖ₑ := by
  let c (ξ : Vec d) : ℂ := ((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I
  let G (ξ : Vec d) := ‖affineFourier (fun x => classicalGradient θ x i) ξ‖ₑ
  let M := ENNReal.ofReal (∫ x, ‖f x‖)
  change ‖c ξ * ((a : ℂ) * (affineFourier f ((1 - s) • ξ) * affineFourier θ (s • ξ)))‖ₑ ≤
    (2 * M) * G (s • ξ)
  have hs₀ : 0 < s := by linarith only [hs₂]
  have hscale : c ξ = (s⁻¹ : ℝ) • c (s • ξ) := by
    dsimp only [c]
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₀.ne'
    field_simp
  have hnorm_f : ‖affineFourier f ((1 - s) • ξ)‖ₑ ≤ M := by
    simpa only [M, ofReal_norm] using ENNReal.ofReal_le_ofReal (norm_affineFourier_le f _)
  have hnorm_a : ‖(a : ℂ)‖ₑ ≤ 1 := by
    simpa only [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (ha)
  have hnorm_s : ‖s⁻¹‖ₑ ≤ (2 : ℝ≥0∞) := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs₀.le),
      ← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀ hs₀).2 (by linarith only [hs₂]))
  have hθrep : ‖c (s • ξ)‖ₑ * ‖affineFourier θ (s • ξ)‖ₑ = G (s • ξ) := by
    rw [← enorm_mul]
    unfold G c
    rw [affineFourier_classicalGradient hθ hθc]
  rw [hscale, enorm_mul (s⁻¹ • c (s • ξ)), enorm_smul,
    enorm_mul (a : ℂ), enorm_mul (affineFourier f ((1 - s) • ξ))]
  calc
    _ = ‖s⁻¹‖ₑ * ‖(a : ℂ)‖ₑ * ‖affineFourier f ((1 - s) • ξ)‖ₑ *
        (‖c (s • ξ)‖ₑ * ‖affineFourier θ (s • ξ)‖ₑ) := by ac_rfl
    _ ≤ 2 * 1 * M * G (s • ξ) := by
      rw [hθrep]
      gcongr
    _ = _ := by rw [mul_one]

/-- The second half of the affine average places its derivative on the
smooth density and costs the (L^1) norm of the source. -/
theorem lintegral_sq_enorm_mul_affineFourier_secondHalf_le {d : ℕ}
    {T : Set ℝ} (hT : MeasurableSet T) (hs : T ⊆ Ioc (1 / 2) 1)
    {a : ℝ → ℝ} (hameas : Measurable a) (hai : IntegrableOn a T)
    (ha : ∀ s ∈ T, |a s| ≤ 1) {f θ : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (i : Fin d) :
    (∫⁻ ξ, ‖((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I *
        affineFourier (affineAverage T a f θ) ξ‖ₑ ^ 2) ≤
      (2 : ℝ≥0∞) ^ (d + 2) * ENNReal.ofReal (∫ x, ‖f x‖) ^ 2 *
        ∫⁻ ξ, ‖affineFourier (fun x => classicalGradient θ x i) ξ‖ₑ ^ 2 := by
  let c (ξ : Vec d) : ℂ := ((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I
  let G (ξ : Vec d) := ‖affineFourier (fun x => classicalGradient θ x i) ξ‖ₑ
  let M := ENNReal.ofReal (∫ x, ‖f x‖)
  have hθi : Integrable θ volume := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hGc : Continuous (fun x => classicalGradient θ x i) :=
    (continuous_apply i).comp (PDE.ContDiff.continuous_classicalGradient hθ)
  have hGi : Integrable (fun x => classicalGradient θ x i) volume :=
    hGc.integrable_of_hasCompactSupport (hθc.fderiv_apply (𝕜 := ℝ) (basisVec i))
  have hG : Measurable G := (continuous_affineFourier hGi).enorm.measurable
  have hK : Measurable (fun q : ℝ × Vec d => G (q.1 • q.2)) := hG.comp (by fun_prop)
  have hpos : T ⊆ Ioi (0 : ℝ) := fun s h => (by norm_num : (0 : ℝ) < 1 / 2).trans (hs h).1
  have hpoint (ξ : Vec d) :
      ‖c ξ * affineFourier (affineAverage T a f θ) ξ‖ₑ ≤ (2 * M) * ∫⁻ s in T, G (s • ξ) := by
    have hmeas : Measurable (fun s : ℝ => G (s • ξ)) :=
      hG.comp (measurable_id.smul_const ξ)
    rw [affineFourier_affineAverage hfm hf hθ.continuous.measurable hθi hT hpos hameas hai,
      ← integral_const_mul, ← lintegral_const_mul _ hmeas]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hT] with s hst
    exact enorm_affineFourier_integrand_secondHalf_le hθ hθc i ξ (hs hst).1.le (ha s hst)
  have hvol : volume T ≤ 1 := by
    have hcast : T ⊆ Ioc (0 : ℝ) 1 := hs.trans (Ioc_subset_Ioc_left (by norm_num))
    refine (measure_mono hcast).trans ?_
    rw [Real.volume_Ioc]
    simp
  calc
    _ ≤ ∫⁻ ξ, ((2 * M) * ∫⁻ s in T, G (s • ξ)) ^ 2 :=
      lintegral_mono fun ξ => pow_le_pow_left' (hpoint ξ) 2
    _ = (2 * M) ^ 2 * ∫⁻ ξ, (∫⁻ s in T, G (s • ξ)) ^ 2 := by
      simp_rw [mul_pow]
      rw [lintegral_const_mul'' _ (hK.aemeasurable.lintegral_prod_left'.pow_const _)]
    _ ≤ (2 * M) ^ 2 * ((volume T) ^ 2 * (2 : ℝ≥0∞) ^ d * ∫⁻ ξ, G ξ ^ 2) :=
      mul_le_mul_right (lintegral_sq_average_smul_le hT (fun _ h => (hs h).1.le) hG) _
    _ ≤ (2 * M) ^ 2 * (1 ^ 2 * (2 : ℝ≥0∞) ^ d * ∫⁻ ξ, G ξ ^ 2) :=
      mul_le_mul_right (mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hvol 2) _) _) _
    _ = _ := by
      rw [one_pow, one_mul, mul_pow, Nat.add_comm d 2, pow_add]
      dsimp only [G, M]
      ring

end IsotropicDrift.Foundations.Bogovskii
