/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SegmentPotentialConvergence
public import IsotropicDrift.Foundations.Bogovskii.RoundLift
import PDEFoundation.Sobolev.H1.ZeroBoundary
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The segment identity under Sobolev approximation

An integrable segment operator respects the smooth
gradient identity in the limit. The value and gradient approximants
are taken in the same Sobolev sequence.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem tendsto_eLpNorm_one_of_tendsto_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : ℕ → X → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (f n) μ)
    (ht : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 1 μ) atTop (𝓝 0) := by
  let A := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have H := ENNReal.Tendsto.const_mul ht (Or.inr hA)
  rw [mul_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => bot_le) fun n => ?_
  rw [mul_comm]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hm n)

private theorem tendsto_integralAverage_of_tendsto_two {d : ℕ} {A : Set (Vec d)}
    (hAt : volume A ≠ ⊤) {f : ℕ → Vec d → ℝ} {g : Vec d → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (volumeOn A)) (hg : MemLp g 2 (volumeOn A))
    (ht : Tendsto (fun n => eLpNorm (f n - g) 2 (volumeOn A)) atTop (𝓝 0)) :
    Tendsto (fun n => integralAverage A (f n)) atTop (𝓝 (integralAverage A g)) := by
  let : IsFiniteMeasure (volumeOn A) := ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact hAt.lt_top⟩
  have h1 := tendsto_eLpNorm_one_of_tendsto_two
    (fun n => ((hf n).sub hg).aestronglyMeasurable) ht
  have ht' : Tendsto (fun n => ‖(∫ x in A, f n x) - ∫ x in A, g x‖) atTop (𝓝 0) := by
    have H : Tendsto (fun n => (eLpNorm (f n - g) 1 (volumeOn A)).toReal) atTop (𝓝 0) := by
      change Tendsto (ENNReal.toReal ∘ fun n => eLpNorm (f n - g) 1 (volumeOn A)) atTop (𝓝 0)
      simpa only [ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => norm_nonneg _) fun n => ?_
    have hFi := (hf n).integrable (by norm_num)
    have hGi := hg.integrable (by norm_num)
    rw [← integral_sub hFi hGi, eLpNorm_one_eq_lintegral_enorm (hFi.sub hGi).aestronglyMeasurable]
    exact ENNReal.toReal_mono (hFi.sub hGi).hasFiniteIntegral.ne (enorm_integral_le_lintegral_enorm _)
  have hI : Tendsto (fun n => ∫ x in A, f n x) atTop (𝓝 (∫ x in A, g x)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr ht'
  exact tendsto_const_nhds.mul hI

/-- The averaged segment formula holds for Sobolev gradients whenever
the value and gradient are given by convergent smooth approximants. -/
theorem segmentPotential_grad_of_supportedApproximation {d : ℕ} (hd : 0 < d)
    {U A V : Set (Vec d)} (hU : IsOpen U) (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hA₀ : volume A ≠ 0) (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V)
    {D : ℝ} (hVD : HasEuclideanDiameterLE V D) (hD : 0 < D)
    (hseg : ∀ x ∈ U, ∀ y ∈ A, segment ℝ y x ⊆ U)
    (u : H1Function U) (ha : u.SupportedSmoothApproximation) :
    segmentPotential U A u.grad =ᵐ[volumeOn U] fun x => integralAverage A u - u x := by
  let F := fun n => classicalGradient (ha.approx n)
  let f := ha.approx
  let g := u.grad
  have hUt := ne_top_of_le_ne_top hV.isSobolevRegularDomain.volume_lt_top.ne (measure_mono hUV)
  have hAt := ne_top_of_le_ne_top hUt (measure_mono hAU)
  let : IsFiniteMeasure (volumeOn U) := ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact hUt.lt_top⟩
  have hf (n : ℕ) : MemLp (f n) 2 (volumeOn U) :=
    ((ha.approx_smooth n).continuous.memLp_of_hasCompactSupport (ha.approx_hasCompactSupport n)).restrict U
  have hFC : ∀ n i, Continuous (fun x => F n x i) := by
    intro n i
    exact ((ha.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hF (n : ℕ) : AEMeasurable (F n) (volumeOn U) :=
    AEMeasurable.of_eval fun i => (hFC n i).aemeasurable
  have hg : AEMeasurable g (volumeOn U) :=
    AEMeasurable.of_eval fun i => (u.gradMemL2 i).aestronglyMeasurable.aemeasurable
  have hF₂ (n : ℕ) : GradMemLpOn U 2 (F n) := by
    intro i
    exact ((hFC n i).memLp_of_hasCompactSupport
      ((ha.approx_hasCompactSupport n).fderiv_apply (𝕜 := ℝ) (basisVec i))).restrict U
  have hNative (G : Vec d → Vec d) (hG : GradMemLpOn U 2 G) :
      MemLp (fun x => vecEuclideanNorm (G x)) 2 (volumeOn U) := by
    have h := gradMemLpOn_iff_memLp_toHilbertVecField.mp hG
    simpa only [HilbertVec.norm_eq_vecEuclideanNorm, toHilbertVecField,
      HilbertVec.toVec_toHilbertVec] using h.norm
  have hF1 (n : ℕ) : IntegrableOn (fun x => vecEuclideanNorm (F n x)) U :=
    (hNative (F n) (hF₂ n)).integrable (by norm_num)
  have hg1 : IntegrableOn (fun x => vecEuclideanNorm (g x)) U :=
    (hNative g u.gradMemL2).integrable (by norm_num)
  have hG2 : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (F n x - g x)) 2 (volumeOn U))
      atTop (𝓝 0) := by
    have H (i : Fin d) : Tendsto (fun n => eLpNorm (fun x => (F n x - g x) i) 2 (volumeOn U))
        atTop (𝓝 0) := ha.tendsto_grad i
    have hS := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => H i)
    simp only [Finset.sum_const_zero] at hS
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS (fun _ => bot_le) fun n => ?_
    exact eLpNorm_vecEuclideanNorm_le_sum (by norm_num)
      (fun i => ((hFC n i).aestronglyMeasurable).sub (u.gradMemL2 i).aestronglyMeasurable)
  have hG1 := tendsto_eLpNorm_one_of_tendsto_two
    (fun n => continuous_vecEuclideanNorm.comp_aestronglyMeasurable
      ((hF n).sub hg).aestronglyMeasurable) hG2
  have hconv := tendsto_segmentPotential_eLpNorm_sub hd hU.measurableSet hA hV hUV (hAU.trans hUV)
    hVD hD hF hg hF1 hg1 hG1
  have hValue : Tendsto (fun n => eLpNorm (f n - ⇑u) 2 (volumeOn U)) atTop (𝓝 0) := ha.tendsto_value
  have hMean := tendsto_integralAverage_of_tendsto_two hAt (fun n => memLpOn_mono hAU (hf n))
    (memLpOn_mono hAU u.memL2) (by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hValue (fun _ => bot_le) fun n => ?_
      exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hAU))
  obtain ⟨ns, hns, hnsP⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hconv).exists_seq_tendsto_ae
  have hVm : TendstoInMeasure (volumeOn U) f atTop (⇑u) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hValue
  obtain ⟨ms, hms, hmsv⟩ := (hVm.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hnsP, hmsv, ae_restrict_mem hU.measurableSet] with x hxP hxv hxU
  have hT := (hMean.comp (hns.tendsto_atTop.comp hms.tendsto_atTop)).sub hxv
  have hQ := hxP.comp hms.tendsto_atTop
  let : IsFiniteMeasure (volumeOn A) := ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact hAt.lt_top⟩
  have hId (n : ℕ) : segmentPotential U A (F n) x = integralAverage A (f n) - f n x :=
    segmentPotential_classicalGradient hA hAt hA₀ (hseg x hxU) (ha.approx_smooth n)
      ((memLpOn_mono hAU (hf n)).integrable (by norm_num))
  exact tendsto_nhds_unique (hQ.congr (fun n => hId (ns (ms n)))) hT

end IsotropicDrift.Foundations.Bogovskii
