/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.KernelStopping
public import PDEFoundation.Measure.LpSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Bounded kernels on finite measure sets

For each fixed truncation, the kernel gives a continuous (L^2)
operator. The bound in this file can depend on the cutoff. Its role is
to pass estimates proved on smooth data to all (L^2) sources.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- A bounded kernel section paired with integrable data is bounded by
its section bound times the (L^1) norm of the source. -/
theorem abs_kernelIntegral_le {d : ℕ} {V : Set (Vec d)} {K : Vec d → Vec d → ℝ}
    (hV : MeasurableSet V) (hK : Measurable (Function.uncurry K)) {M : ℝ}
    (hM : ∀ x ∈ V, ∀ z ∈ V, |K x z| ≤ M) {f : Vec d → ℝ} (hf : IntegrableOn f V)
    {x : Vec d} (hx : x ∈ V) :
    |kernelIntegral V K f x| ≤ M * ∫ z in V, |f z| := by
  have hInt := integrableOn_kernel_mul hV hK hM hf hx
  calc
    _ ≤ ∫ z in V, |K x z * f z| := by
      simpa only [kernelIntegral, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volumeOn V) (fun z => K x z * f z)
    _ ≤ ∫ z in V, M * |f z| := by
      apply setIntegral_mono_on hInt.abs (hf.abs.const_mul M) hV
      intro z hz
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hM x hx z hz) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

private theorem kernelIntegral_ae_congr {d : ℕ} {V : Set (Vec d)}
    {K : Vec d → Vec d → ℝ} {f g : Vec d → ℝ} (he : f =ᵐ[volumeOn V] g) :
    kernelIntegral V K f = kernelIntegral V K g := by
  funext x
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz]

/-- Bounded cutoff kernels take integrable input to every finite or
infinite (L^p) space on a finite-measure region. -/
theorem memLp_kernelIntegral {d : ℕ} {V : Set (Vec d)}
    (hV : MeasurableSet V) [IsFiniteMeasure (volumeOn V)] {K : Vec d → Vec d → ℝ}
    (hK : Measurable (Function.uncurry K)) {M : ℝ}
    (hM : ∀ x ∈ V, ∀ z ∈ V, |K x z| ≤ M) {f : Vec d → ℝ} (hf : IntegrableOn f V)
    (p : ℝ≥0∞) : MemLp (kernelIntegral V K f) p (volumeOn V) := by
  apply MemLp.of_bound (measurable_kernelIntegral V hK hf.aemeasurable).aestronglyMeasurable
    (M * ∫ z in V, |f z|)
  filter_upwards [ae_restrict_mem hV] with x hx
  rw [Real.norm_eq_abs]
  exact abs_kernelIntegral_le hV hK hM hf hx

private theorem norm_toLp_kernelIntegral_le {d : ℕ} {V : Set (Vec d)}
    (hV : MeasurableSet V) [IsFiniteMeasure (volumeOn V)] {K : Vec d → Vec d → ℝ}
    (hK : Measurable (Function.uncurry K)) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ x ∈ V, ∀ z ∈ V, |K x z| ≤ M) (f : ScalarLp V 2) :
    ‖(memLp_kernelIntegral hV hK hM ((Lp.memLp f).integrable (by norm_num)) 2).toLp
      (kernelIntegral V K f)‖ ≤ M * (volume V).toReal * ‖f‖ := by
  let F := kernelIntegral V K f
  have hfi : IntegrableOn f V := (Lp.memLp f).integrable (by norm_num)
  have hFm : MemLp F 2 (volumeOn V) := memLp_kernelIntegral hV hK hM hfi 2
  have hfi' : eLpNorm f 1 (volumeOn V) = ENNReal.ofReal (∫ z in V, |f z|) := by
    rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f),
      ofReal_integral_eq_lintegral_ofReal hfi.abs (ae_of_all _ fun _ => abs_nonneg _)]
    simp only [← Real.norm_eq_abs, ofReal_norm]
  have h₂ : eLpNorm f 1 (volumeOn V) ≤ eLpNorm f 2 (volumeOn V) * volume V ^ (1 / 2 : ℝ) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volumeOn V)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.aestronglyMeasurable f)
    simpa only [volumeOn, Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      div_one, (by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2)] using h
  have hLp : eLpNorm F 2 (volumeOn V) ≤ (ENNReal.ofReal M * volume V) *
      eLpNorm f 2 (volumeOn V) := by
    let B := M * ∫ z in V, |f z|
    have hB : 0 ≤ B := mul_nonneg hM₀ (integral_nonneg fun _ => abs_nonneg _)
    have hBound := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hFm.aestronglyMeasurable
      (C := B) (show ∀ᵐ x ∂volumeOn V, ‖F x‖ ≤ B from by
        filter_upwards [ae_restrict_mem hV] with x hx
        rw [Real.norm_eq_abs]
        exact abs_kernelIntegral_le hV hK hM hfi hx)
    calc
      _ ≤ ENNReal.ofReal B * volume V ^ (1 / 2 : ℝ) := by
        simpa only [volumeOn, Measure.restrict_apply_univ, ENNReal.toReal_ofNat, one_div, mul_comm] using hBound
      _ ≤ (ENNReal.ofReal M * (eLpNorm f 2 (volumeOn V) * volume V ^ (1 / 2 : ℝ))) *
          volume V ^ (1 / 2 : ℝ) := by
        dsimp only [B]
        rw [ENNReal.ofReal_mul hM₀, ← hfi']
        exact mul_le_mul_left (mul_le_mul_right h₂ _) _
      _ = _ := by
        rw [mul_assoc (ENNReal.ofReal M), mul_assoc (eLpNorm f 2 _),
          ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
          ENNReal.rpow_one, mul_left_comm, ← mul_assoc]
        ring
  have hVfin : volume V ≠ ⊤ := by
    have h := measure_lt_top (volumeOn V) univ
    simpa only [volumeOn, Measure.restrict_apply_univ] using h.ne
  rw [Lp.norm_def, eLpNorm_congr_ae hFm.coeFn_toLp, Lp.norm_def]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM₀] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin)
      (Lp.memLp f).eLpNorm_ne_top) hLp

/-- The cutoff kernel action on the scalar (L^2) quotient. -/
noncomputable def kernelIntegralCLM₂ {d : ℕ} {V : Set (Vec d)}
    (hV : MeasurableSet V) [IsFiniteMeasure (volumeOn V)] {K : Vec d → Vec d → ℝ}
    (hK : Measurable (Function.uncurry K)) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ x ∈ V, ∀ z ∈ V, |K x z| ≤ M) :
    ScalarLp V 2 →L[ℝ] ScalarLp V 2 := by
  let K₂ (f : ScalarLp V 2) : ScalarLp V 2 :=
    (memLp_kernelIntegral hV hK hM ((Lp.memLp f).integrable (by norm_num)) 2).toLp (kernelIntegral V K f)
  have hK₂ (f : ScalarLp V 2) : ⇑(K₂ f) =ᵐ[volumeOn V] kernelIntegral V K f :=
    MemLp.coeFn_toLp _
  let T : ScalarLp V 2 →ₗ[ℝ] ScalarLp V 2 :=
    { toFun := K₂
      map_add' := by
        intro f g
        have he := kernelIntegral_ae_congr (K := K) (Lp.coeFn_add f g)
        apply Lp.ext
        filter_upwards [hK₂ (f + g), hK₂ f, hK₂ g, Lp.coeFn_add (K₂ f) (K₂ g),
          ae_restrict_mem hV] with x hfg hf hg hsum hx
        rw [hfg, he, hsum, Pi.add_apply, hf, hg, kernelIntegral, kernelIntegral, kernelIntegral]
        simp only [Pi.add_apply, mul_add]
        exact integral_add
          (integrableOn_kernel_mul hV hK hM ((Lp.memLp f).integrable (by norm_num)) hx)
          (integrableOn_kernel_mul hV hK hM ((Lp.memLp g).integrable (by norm_num)) hx)
      map_smul' := by
        intro a f
        have he := kernelIntegral_ae_congr (K := K) (Lp.coeFn_smul a f)
        apply Lp.ext
        filter_upwards [hK₂ (a • f), hK₂ f, Lp.coeFn_smul a (K₂ f)]
          with x hAf hf hsmul
        simp only [RingHom.id_apply, hAf, he, hsmul, Pi.smul_apply, smul_eq_mul, hf]
        unfold kernelIntegral
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun z => by simp only [Pi.smul_apply, smul_eq_mul]; ring }
  exact T.mkContinuous (M * (volume V).toReal) (norm_toLp_kernelIntegral_le hV hK hM₀ hM)

/-- The quotient operator agrees almost everywhere with the integral
of any representative of its input. -/
theorem coeFn_kernelIntegralCLM₂ {d : ℕ} {V : Set (Vec d)}
    (hV : MeasurableSet V) [IsFiniteMeasure (volumeOn V)] {K : Vec d → Vec d → ℝ}
    (hK : Measurable (Function.uncurry K)) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ x ∈ V, ∀ z ∈ V, |K x z| ≤ M) {f : Vec d → ℝ} (hf : MemLp f 2 (volumeOn V)) :
    ⇑(kernelIntegralCLM₂ hV hK hM₀ hM (hf.toLp f)) =ᵐ[volumeOn V] kernelIntegral V K f := by
  let F := hf.toLp f
  change ⇑((memLp_kernelIntegral hV hK hM ((Lp.memLp F).integrable (by norm_num)) 2).toLp
    (kernelIntegral V K F)) =ᵐ[volumeOn V] kernelIntegral V K f
  rw [← kernelIntegral_ae_congr (K := K) hf.coeFn_toLp]
  exact MemLp.coeFn_toLp _

end IsotropicDrift.Foundations.Bogovskii
