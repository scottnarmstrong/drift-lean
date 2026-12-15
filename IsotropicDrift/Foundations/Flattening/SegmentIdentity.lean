/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SegmentPotential
public import PDEFoundation.Sobolev.H1.Basic
import IsotropicDrift.Foundations.Bogovskii.CenteredSegmentPrimitive
import PDEFoundation.Sobolev.W1p.ConvexApprox.Density
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The segment identity on a full sampling ball

The ambient smooth convex approximants converge in both value and gradient
on the ball. The segment identity passes to the limit without a zero-trace
condition on the function.
-/

public section

open Filter MeasureTheory Set PDE
open scoped ENNReal Topology ContDiff

namespace IsotropicDrift.Foundations.Flattening

open Bogovskii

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

/-- Applied to a Sobolev gradient, the ballwise segment operator subtracts
the function from its mean. -/
theorem segmentPotential_ball_gradient {d : ℕ} (hd : 0 < d) (c : Vec d)
    {r : ℝ} (hr : 0 < r) (u : H1Function (euclideanBall c r)) :
    segmentPotential (euclideanBall c r) (euclideanBall c r) u.grad =ᵐ[volumeOn (euclideanBall c r)]
      fun x => integralAverage (euclideanBall c r) u - u x := by
  let L := euclideanBall c r
  let hL := isOpenBoundedConvexDomain_euclideanBall c hr
  let : IsFiniteMeasure (volumeOn L) := isFiniteMeasure_volumeOn_euclideanBall c hr.le
  have hc : c ∈ L := by
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hr
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.mp hL.isOpen c hc
  have hhalf : 0 < ε / 2 := half_pos hε
  have hb : Metric.closedBall c (ε / 2) ⊆ L :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεL
  let hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let w := W1pFunction.convexApproxSmoothW1p hL hp u.toW1pFunction c hhalf
  let f (n : ℕ) : Vec d → ℝ := (w n).toFun
  let F (n : ℕ) : Vec d → Vec d := (w n).grad
  have hF (n : ℕ) : IntegrableNativeFieldOn L (F n) :=
    integrableNativeFieldOn_h1Gradient (volume_euclideanBall_ne_top c hr.le) (w n).toH1Function
  have hg : IntegrableNativeFieldOn L u.grad :=
    integrableNativeFieldOn_h1Gradient (volume_euclideanBall_ne_top c hr.le) u
  have hValue : Tendsto (fun n => eLpNorm (f n - ⇑u) 2 (volumeOn L)) atTop (𝓝 0) :=
    W1pFunction.tendsto_convexApproxSmoothW1p_toFun_eLpNorm_sub hL hp hpt u.toW1pFunction hb hhalf
  have hGrad : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (F n x - u.grad x))
      2 (volumeOn L)) atTop (𝓝 0) :=
    W1pFunction.tendsto_convexApproxSmoothW1p_grad_euclidean_eLpNorm_sub
      hL hp hpt u.toW1pFunction hb hhalf
  have hGradOne := tendsto_eLpNorm_one_of_tendsto_two
    (fun n => continuous_vecEuclideanNorm.comp_aestronglyMeasurable
      (((hF n).1.sub hg.1).aestronglyMeasurable)) hGrad
  have hMean : Tendsto (fun n => integralAverage L (f n)) atTop (𝓝 (integralAverage L u)) :=
    W1pFunction.tendsto_convexApproxSmoothW1p_integralAverage hL hp hpt
      u.toW1pFunction hb hhalf (volume_euclideanBall_pos c hr)
  have hconv := tendsto_segmentPotential_eLpNorm_sub hd hL.measurableSet hL.measurableSet
    hL Subset.rfl Subset.rfl (hasEuclideanDiameterLE_euclideanBall c hr) (by positivity)
    (fun n => (hF n).1) hg.1 (fun n => (hF n).2) hg.2 hGradOne
  obtain ⟨ns, hns, hn⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hconv).exists_seq_tendsto_ae
  have hVm : TendstoInMeasure (volumeOn L) f atTop (⇑u) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hValue
  obtain ⟨ms, hms, hm⟩ := (hVm.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hn, hm, ae_restrict_mem hL.measurableSet] with x hxP hxv hxL
  have hT := (hMean.comp (hns.tendsto_atTop.comp hms.tendsto_atTop)).sub hxv
  have hQ := hxP.comp hms.tendsto_atTop
  have hId (n : ℕ) : segmentPotential L L (F n) x = integralAverage L (f n) - f n x := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (f n) :=
      W1pFunction.contDiff_convexApproxSmoothW1p_toFun hL hp u.toW1pFunction c hhalf n
    change segmentPotential L L (w n).grad x = _
    rw [show (w n).grad = classicalGradient (f n) by
      simp only [f, w, W1pFunction.convexApproxSmoothW1p_grad,
        W1pFunction.convexApproxSmoothW1p_toFun]]
    exact segmentPotential_classicalGradient hL.measurableSet (volume_euclideanBall_ne_top c hr.le)
      (volume_euclideanBall_pos c hr).ne' (fun _ hy => hL.convex.segment_subset hy hxL)
      hf ((w n).memLp.integrable (by norm_num))
  exact tendsto_nhds_unique (hQ.congr (fun n => hId (ns (ms n)))) hT

end IsotropicDrift.Foundations.Flattening
