/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.DilationSchur
public import IsotropicDrift.Foundations.Bogovskii.FourierDerivative

/-!
# First-half Fourier derivative estimate

For Section 2 of an earlier version and Section 4 of an earlier version. Smoothness of the centre
density and the weighted estimate for dilations give an (L^2) bound on
each differentiated Fourier integral, uniformly in its time truncation
within the first half of the segment.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The frequency multiplier for each first-half coordinate derivative
is bounded on (L^2) in the frequency variable. The same constant works
on any measurable subset of the first half of the segment. -/
theorem lintegral_sq_enorm_smul_affineFourier_le {d : ℕ} {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (i : Fin d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {T : Set ℝ}, MeasurableSet T →
      T ⊆ Ioc 0 (1 / 2) → ∀ {a : ℝ → ℝ}, Measurable a → IntegrableOn a T →
      (∀ s ∈ T, |a s| ≤ 1) → ∀ {f : Vec d → ℝ}, Measurable f → Integrable f →
      (∫⁻ ξ, ‖ξ i • affineFourier (affineAverage T a f θ) ξ‖ₑ ^ 2) ≤
        C * ∫⁻ ξ, ‖affineFourier f ξ‖ₑ ^ 2 := by
  obtain ⟨M, hM, hMbound⟩ := norm_affineFourier_le_div_sq hθ hθc i
  let C := ENNReal.ofReal M
  refine ⟨C ^ 2 * (2 : ℝ≥0∞) ^ (d + 1), ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top (by simp)), ?_⟩
  intro T hT hThalf a hameas hai ha f hfm hf
  have hθi : Integrable θ volume := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hfcont := continuous_affineFourier hf
  have hpos : T ⊆ Ioi (0 : ℝ) := fun _ h => (hThalf h).1
  let W (s : ℝ) (ξ : Vec d) := ENNReal.ofReal (|ξ i| / (1 + s * |ξ i|) ^ 2)
  let g (ξ : Vec d) := ‖affineFourier f ξ‖ₑ
  have hkernel : Measurable (fun q : ℝ × Vec d => W q.1 q.2 * g ((1 - q.1) • q.2)) := by
    have habs : Measurable (fun q : ℝ × Vec d => |q.2 i|) :=
      continuous_abs.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
    have hfmeas := hfcont.measurable
    dsimp only [W, g]
    fun_prop
  have hpoint (ξ : Vec d) :
      ‖ξ i • affineFourier (affineAverage T a f θ) ξ‖ₑ ≤
        C * ∫⁻ s in T, W s ξ * g ((1 - s) • ξ) := by
    have hsmeas : Measurable (fun s : ℝ => W s ξ * g ((1 - s) • ξ)) :=
      hkernel.comp (measurable_id.prodMk measurable_const)
    rw [affineFourier_affineAverage hfm hf hθ.continuous.measurable hθi hT hpos hameas hai,
      ← integral_smul, ← lintegral_const_mul _ hsmeas]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hT] with s hs
    have hs₀ : 0 ≤ s := (hThalf hs).1.le
    have hdens : ‖affineFourier θ (s • ξ)‖ ≤ M / (1 + s * |ξ i|) ^ 2 := by
      simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs₀] using hMbound (s • ξ)
    have hscalar : |ξ i| * (|a s| * (‖affineFourier f ((1 - s) • ξ)‖ *
          ‖affineFourier θ (s • ξ)‖)) ≤
        M * (|ξ i| / (1 + s * |ξ i|) ^ 2 * ‖affineFourier f ((1 - s) • ξ)‖) := by
      calc
        _ ≤ |ξ i| * (1 * (‖affineFourier f ((1 - s) • ξ)‖ * (M / (1 + s * |ξ i|) ^ 2))) := by
          gcongr
          exact ha s hs
        _ = _ := by ring
    simpa only [C, W, g, ← ofReal_norm, norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      ENNReal.ofReal_mul hM, ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) (sq_nonneg _))] using
        ENNReal.ofReal_le_ofReal hscalar
  calc
    _ ≤ ∫⁻ ξ, (C * ∫⁻ s in T, W s ξ * g ((1 - s) • ξ)) ^ 2 :=
      lintegral_mono fun ξ => pow_le_pow_left' (hpoint ξ) 2
    _ = C ^ 2 * ∫⁻ ξ, (∫⁻ s in T, W s ξ * g ((1 - s) • ξ)) ^ 2 := by
      simp_rw [mul_pow]
      rw [lintegral_const_mul'' _ (hkernel.aemeasurable.lintegral_prod_left'.pow_const _)]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_right
        (lintegral_sq_frequencyAverage_le i hT hThalf hfcont.enorm.measurable) _

end IsotropicDrift.Foundations.Bogovskii
