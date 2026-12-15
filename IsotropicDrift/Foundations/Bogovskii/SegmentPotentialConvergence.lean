/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SegmentPotentialAlgebra
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Convergence of segment potentials on bounded patches

Representative invariance extends the bounded operation
to rough almost-everywhere measurable data. Convergence in (L^1)
of the Euclidean input magnitudes implies convergence in measure of
the scalar potentials.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The potential is measurable for a datum given almost everywhere
on the solve patch. -/
theorem measurable_segmentPotential_of_aemeasurable {d : ℕ} {U A : Set (Vec d)}
    (hU : MeasurableSet U) {F : Vec d → Vec d} (hF : AEMeasurable F (volumeOn U)) :
    Measurable (segmentPotential U A F) := by
  rw [segmentPotential_congr_ae hU hF.ae_eq_mk]
  exact measurable_segmentPotential hU hF.measurable_mk

/-- The (L^1) estimate holds for native almost-everywhere representatives. -/
theorem eLpNorm_segmentPotential_one_le_of_aemeasurable {d : ℕ} (hd : 0 < d)
    {U A V : Set (Vec d)} (hU : MeasurableSet U) (hA : MeasurableSet A) (hV : IsOpenBoundedConvexDomain V)
    (hUV : U ⊆ V) (hAV : A ⊆ V) {D : ℝ} (hVD : HasEuclideanDiameterLE V D) (hD : 0 < D)
    {F : Vec d → Vec d} (hF : AEMeasurable F (volumeOn U)) :
    eLpNorm (segmentPotential U A F) 1 (volumeOn U) ≤
      (ENNReal.ofReal ((volume A).toReal⁻¹ * (D ^ d / d)) *
        (∫⁻ z in euclideanBall (0 : Vec d) (D + 1),
          ENNReal.ofReal (vecEuclideanNorm z ^ ((1 : ℝ) - d)))) *
      eLpNorm (fun x => vecEuclideanNorm (F x)) 1 (volumeOn U) := by
  rw [segmentPotential_congr_ae hU hF.ae_eq_mk,
    eLpNorm_congr_ae (hF.ae_eq_mk.mono (fun _ hx => congrArg vecEuclideanNorm hx))]
  exact eLpNorm_segmentPotential_one_le hd hU hA hV hUV hAV hVD hD hF.measurable_mk

/-- The pointwise Riesz bound holds for native almost-everywhere representatives. -/
theorem enorm_segmentPotential_le_riesz_of_aemeasurable {d : ℕ} (hd : 0 < d)
    {U A : Set (Vec d)} (hU : MeasurableSet U) (hA : MeasurableSet A)
    {D : ℝ} (hD : 0 < D) {x : Vec d} (hAx : ∀ y ∈ A, vecEuclideanNorm (x - y) ≤ D)
    {F : Vec d → Vec d} (hF : AEMeasurable F (volumeOn U)) :
    ‖segmentPotential U A F x‖ₑ ≤
      ENNReal.ofReal ((volume A).toReal⁻¹ * (D ^ d / d)) *
        lintegralRieszOn U (fun z => ENNReal.ofReal (vecEuclideanNorm (F z))) x := by
  rw [segmentPotential_congr_ae hU hF.ae_eq_mk,
    lintegralRieszOn_congr_ae
      (hF.ae_eq_mk.mono fun _ hx => congrArg (fun y => ENNReal.ofReal (vecEuclideanNorm y)) hx)]
  exact enorm_segmentPotential_le_riesz hd hU hA hD hAx hF.measurable_mk

/-- Difference of segment primitives, in the restricted-volume class. -/
theorem segmentPotential_sub_ae_of_aemeasurable {d : ℕ} (hd : 0 < d) {U A V : Set (Vec d)}
    (hU : MeasurableSet U) (hA : MeasurableSet A) (hV : IsOpenBoundedConvexDomain V)
    (hUV : U ⊆ V) (hAV : A ⊆ V) {D : ℝ} (hVD : HasEuclideanDiameterLE V D) (hD : 0 < D)
    {F G : Vec d → Vec d} (hF : AEMeasurable F (volumeOn U)) (hG : AEMeasurable G (volumeOn U))
    (hFI : IntegrableOn (fun x => vecEuclideanNorm (F x)) U)
    (hGI : IntegrableOn (fun x => vecEuclideanNorm (G x)) U) :
    segmentPotential U A (F - G) =ᵐ[volumeOn U] segmentPotential U A F - segmentPotential U A G := by
  rw [segmentPotential_congr_ae hU (hF.ae_eq_mk.sub hG.ae_eq_mk),
    segmentPotential_congr_ae hU hF.ae_eq_mk, segmentPotential_congr_ae hU hG.ae_eq_mk]
  exact segmentPotential_sub_ae hd hU hA hV hUV hAV hVD hD hF.measurable_mk hG.measurable_mk
    (hFI.congr (hF.ae_eq_mk.mono fun _ hx => congrArg vecEuclideanNorm hx))
    (hGI.congr (hG.ae_eq_mk.mono fun _ hx => congrArg vecEuclideanNorm hx))

/-- The local potential is continuous in the (L^1) seminorm. -/
theorem tendsto_segmentPotential_eLpNorm_sub {d : ℕ} (hd : 0 < d) {U A V : Set (Vec d)}
    (hU : MeasurableSet U) (hA : MeasurableSet A) (hV : IsOpenBoundedConvexDomain V)
    (hUV : U ⊆ V) (hAV : A ⊆ V) {D : ℝ} (hVD : HasEuclideanDiameterLE V D) (hD : 0 < D)
    {F : ℕ → Vec d → Vec d} {G : Vec d → Vec d}
    (hF : ∀ n, AEMeasurable (F n) (volumeOn U)) (hG : AEMeasurable G (volumeOn U))
    (hFI : ∀ n, IntegrableOn (fun x => vecEuclideanNorm (F n x)) U)
    (hGI : IntegrableOn (fun x => vecEuclideanNorm (G x)) U)
    (h : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (F n x - G x)) 1 (volumeOn U)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (segmentPotential U A (F n) - segmentPotential U A G) 1
      (volumeOn U)) atTop (𝓝 0) := by
  let C := ENNReal.ofReal ((volume A).toReal⁻¹ * (D ^ d / d)) *
    ∫⁻ z in euclideanBall (0 : Vec d) (D + 1),
      ENNReal.ofReal (vecEuclideanNorm z ^ ((1 : ℝ) - d))
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (lintegral_riesz_kernel_euclideanBall_lt_top hd (by positivity)).ne
  have ht := ENNReal.Tendsto.const_mul h (Or.inr hC)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) fun n => ?_
  rw [← eLpNorm_congr_ae (segmentPotential_sub_ae_of_aemeasurable hd hU hA hV hUV hAV hVD hD
    (hF n) hG (hFI n) hGI)]
  exact eLpNorm_segmentPotential_one_le_of_aemeasurable hd hU hA hV hUV hAV hVD hD ((hF n).sub hG)

end IsotropicDrift.Foundations.Bogovskii
