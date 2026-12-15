/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.TruncatedDerivative
public import IsotropicDrift.Foundations.Bogovskii.TruncationWeight
public import IsotropicDrift.Foundations.Bogovskii.KernelL2
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.TestSubmodule

/-!
# Uniform (L^2) bounds on the cutoff kernel

The smooth bound is supplied by the affine Fourier estimate.
For a fixed truncation the integral is a continuous (L^2) map, so
the bound passes to the dense completion and is still uniform in the
truncation.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE
open Homogenization (H1WeakTestFunction denseRange_h1WeakTestFunction_toScalarL2)

private theorem smoothData_eLpNorm_truncatedRay_le {d : ℕ} (hd : 0 < d)
    {V : Set (Vec d)} (hV : IsOpen V) [IsFiniteMeasure (volumeOn V)]
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (i : Fin d)
    {C : ℝ≥0∞} {ε : ℝ} (hε : 0 < ε) {a : ℝ → ℝ} (ha : Measurable a)
    (ha₁ : ∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1)
    (hFourier : ∀ f : H1WeakTestFunction V,
      eLpNorm (fun x => classicalGradient (affineAverage (Ioc ε 1) a f.toFun θ) x i) 2 volume ≤
        C * (eLpNorm f.toFun 2 volume + eLpNorm f.toFun 1 volume))
    (φ : H1WeakTestFunction V) :
    eLpNorm (kernelIntegral V (scalarRayIntegral (d - 1) (truncatedRayWeight ε a)
      (fun x => classicalGradient θ x i)) φ.toFun) 2 (volumeOn V) ≤
      (C * (1 + volume V ^ (1 / 2 : ℝ))) * eLpNorm φ.toFun 2 (volumeOn V) := by
  let K := scalarRayIntegral (d - 1) (truncatedRayWeight ε a) (fun x => classicalGradient θ x i)
  have hφ (x : Vec d) (hx : x ∉ V) : φ.toFun x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => hx (φ.support_subset hh))
  have hg : kernelIntegral V K φ.toFun =
      fun x => classicalGradient (affineAverage (Ioc ε 1) a φ.toFun θ) x i := by
    funext x
    rw [classicalGradient_affineAverage_truncated_eq_ray (by omega : 1 ≤ d) hε ha
      (integrableOn_timeWeight measurableSet_Ioc (Ioc_subset_Ioc_left hε.le) ha ha₁)
      φ.smooth.continuous.measurable (φ.smooth.continuous.integrable_of_hasCompactSupport φ.compactSupport)
      hθ hθc]
    unfold kernelIntegral
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      exact ae_of_all _ fun z => mul_comm _ _
    · exact fun z hz => by rw [hφ z hz, mul_zero]
  have hn (p : ℝ≥0∞) :
      eLpNorm φ.toFun p volume = eLpNorm φ.toFun p (volumeOn V) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hV.measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hφ x hx]
  have h₁ : eLpNorm φ.toFun 1 (volumeOn V) ≤
      eLpNorm φ.toFun 2 (volumeOn V) * volume V ^ (1 / 2 : ℝ) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volumeOn V)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) φ.smooth.continuous.aestronglyMeasurable
    simpa only [volumeOn, Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      div_one, (by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2)] using h
  rw [hg]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ((hFourier φ).trans ?_)
  rw [hn 1, hn 2]
  refine (mul_le_mul_right (add_le_add le_rfl h₁) _).trans_eq ?_
  ring

/-- The quadratic norm of the derivative kernel on a fixed open
finite-measure region is uniform over positive time cutoffs. -/
theorem exists_lintegral_sq_truncatedRay_le {d : ℕ} (hd : 0 < d)
    {V : Set (Vec d)} (hV : IsOpen V) (hVfin : volume V ≠ ⊤)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (i : Fin d) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {a : ℝ → ℝ}, Measurable a →
      (∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) → ∀ {ε : ℝ}, 0 < ε →
      ∀ {M : ℝ}, 0 ≤ M →
      let K := scalarRayIntegral (d - 1) (truncatedRayWeight ε a) (fun x => classicalGradient θ x i)
      (∀ x ∈ V, ∀ z ∈ V, |K x z| ≤ M) →
      ∀ f : Vec d → ℝ, MemLp f 2 (volumeOn V) →
        (∫⁻ x in V, ‖kernelIntegral V K f x‖ₑ ^ 2) ≤ D * ∫⁻ x in V, ‖f x‖ₑ ^ 2 := by
  obtain ⟨C, hC, hCbound⟩ := exists_eLpNorm_classicalGradient_timeTruncation_L2 hθ hθc i
  let B := C * (1 + volume V ^ (1 / 2 : ℝ))
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, ENNReal.rpow_ne_top_of_nonneg (by positivity) hVfin⟩)
  refine ⟨B ^ 2, ENNReal.pow_ne_top hB, ?_⟩
  intro a ha ha₁ ε hε M hM₀ K hM f hf
  let : IsFiniteMeasure (volumeOn V) := ⟨by
    rw [volumeOn, Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hVfin⟩
  let g : Vec d → ℝ := fun x => classicalGradient θ x i
  have hg : Continuous g :=
    (continuous_apply i).comp (PDE.ContDiff.continuous_classicalGradient (hθ.of_le (by simp)))
  have hK : Measurable (Function.uncurry K) :=
    measurable_scalarRayIntegral hg _ (measurable_truncatedRayWeight ha ε)
  let T := kernelIntegralCLM₂ hV.measurableSet hK hM₀ hM
  have hT (v : Vec d → ℝ) (hv : MemLp v 2 (volumeOn V)) :
      ‖T (hv.toLp v)‖ = (eLpNorm (kernelIntegral V K v) 2 (volumeOn V)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_kernelIntegralCLM₂ hV.measurableSet hK hM₀ hM hv)]
  have hOn (φ : H1WeakTestFunction V) : ‖T φ.toScalarL2‖ ≤ B.toReal * ‖φ.toScalarL2‖ := by
    have hφ : φ.memScalarL2.toLp φ.toFun = φ.toScalarL2 := rfl
    rw [← hφ, hT, Lp.norm_def, eLpNorm_congr_ae φ.memScalarL2.coeFn_toLp, ← ENNReal.toReal_mul]
    apply ENNReal.toReal_mono (ENNReal.mul_ne_top hB φ.memScalarL2.eLpNorm_ne_top)
    exact smoothData_eLpNorm_truncatedRay_le hd hV hθ hθc i hε ha ha₁
      (fun ψ => hCbound ψ.smooth ψ.compactSupport ha ha₁ hε) φ
  have hAll : ∀ u : ScalarLp V 2, ‖T u‖ ≤ B.toReal * ‖u‖ :=
    isClosed_property (denseRange_h1WeakTestFunction_toScalarL2 hV hVfin)
      (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) hOn
  have hb := hAll (hf.toLp f)
  rw [hT, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp, ← ENNReal.toReal_mul] at hb
  have ht_ae := coeFn_kernelIntegralCLM₂ hV.measurableSet hK hM₀ hM hf
  have ht : MemLp (kernelIntegral V K f) 2 (volumeOn V) :=
    (Lp.memLp (T (hf.toLp f))).ae_eq ht_ae
  have he := (ENNReal.toReal_le_toReal ht.eLpNorm_ne_top
    (ENNReal.mul_ne_top hB hf.eLpNorm_ne_top)).mp hb
  rw [lintegral_enorm_sq_eq_eLpNorm_sq ht.aestronglyMeasurable,
    lintegral_enorm_sq_eq_eLpNorm_sq hf.aestronglyMeasurable, ← mul_pow]
  exact pow_le_pow_left' he 2

end IsotropicDrift.Foundations.Bogovskii
