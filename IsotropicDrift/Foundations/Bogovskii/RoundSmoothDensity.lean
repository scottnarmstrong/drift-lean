/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.CompactSmoothCutoff
public import PDEFoundation.Sobolev.W1p.ConvexApprox.Density

/-!
# Compact smooth extensions of the convex approximants on the unit ball

A single cutoff equal to one near the closed unit ball
makes the existing convex approximants compactly supported.
-/

public section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Every coordinate of the classical gradient of a (C^1) scalar
function is continuous. -/
theorem continuous_classicalGradient_coordinate {d : ℕ} {u : Vec d → ℝ}
    (hu : ContDiff ℝ 1 u) (i : Fin d) : Continuous (fun x => classicalGradient u x i) := by
  simp only [classicalGradient_apply]
  exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- A unit-ball Sobolev representative has ambient compact smooth
approximants for the value and Euclidean gradient norms on the ball. -/
theorem exists_roundSmoothDensity {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (u : W1pFunction (euclideanBall (0 : Vec d) 1) p) :
    ∃ φ : ℕ → Vec d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) p
        (volumeOn (euclideanBall (0 : Vec d) 1))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (classicalGradient (φ n) x - u.grad x)) p
        (volumeOn (euclideanBall (0 : Vec d) 1))) atTop (𝓝 0) := by
  let U := euclideanBall (0 : Vec d) 1
  let hU := isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos
  have h0 : (0 : Vec d) ∈ U := by
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one).mpr
    rw [sub_zero, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact zero_lt_one
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU.isOpen 0 h0
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hball : Metric.closedBall (0 : Vec d) r ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεU
  let K := euclideanClosedBall (0 : Vec d) 1
  obtain ⟨η, hη, hηcs, _, hηone⟩ := exists_compactSmoothCutoff_one_nhds
    (isCompact_euclideanClosedBall (0 : Vec d) zero_le_one) isOpen_univ (subset_univ _)
  let w := W1pFunction.convexApproxSmoothW1p hU hp u (0 : Vec d) hr
  let φ (n : ℕ) : Vec d → ℝ := η * (w n).toFun
  have hs (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (w n).toFun := by
    rw [W1pFunction.convexApproxSmoothW1p_toFun]
    exact contDiff_convexApproxSmoothRepresentative hU.measurableSet
      (isConvexApproxKernel_unitConvexApproxKernel (d := d)) hp u.memLp hr
      (unitConvexApproxScale_pos n)
  have heq {x : Vec d} (hx : x ∈ U) (n : ℕ) : φ n =ᶠ[𝓝 x] (w n).toFun := by
    have hxK : x ∈ K := euclideanBall_subset_euclideanClosedBall (0 : Vec d) 1 hx
    filter_upwards [hηone.filter_mono (nhds_le_nhdsSet hxK)] with y hy
    simp only [φ, Pi.mul_apply, hy, one_mul]
  refine ⟨φ, fun n => hη.mul (hs n), fun _ => hηcs.mul_right, ?_, ?_⟩
  · have ht := W1pFunction.tendsto_convexApproxSmoothW1p_toFun_eLpNorm_sub hU hp hpt u hball hr
    have he (n : ℕ) : eLpNorm (fun x => φ n x - u x) p (volumeOn U) =
        eLpNorm (fun x => (w n).toFun x - u x) p (volumeOn U) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      rw [(heq hx n).self_of_nhds]
    change Tendsto (fun n => eLpNorm _ p (volumeOn U)) atTop (𝓝 0)
    exact ht.congr (fun n => (he n).symm)
  · have ht := W1pFunction.tendsto_convexApproxSmoothW1p_grad_euclidean_eLpNorm_sub hU hp hpt u hball hr
    have he (n : ℕ) : eLpNorm (fun x => vecEuclideanNorm (classicalGradient (φ n) x - u.grad x)) p (volumeOn U) =
        eLpNorm (fun x => vecEuclideanNorm ((w n).grad x - u.grad x)) p (volumeOn U) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      have hfd := (((hs n).differentiable (by simp) x).hasFDerivAt.congr_of_eventuallyEq (heq hx n)).fderiv
      have hgrad : classicalGradient (φ n) x = (w n).grad x := by
        dsimp only [w]
        rw [W1pFunction.convexApproxSmoothW1p_grad]
        ext i
        rw [classicalGradient_apply, classicalGradient_apply, hfd]
        rfl
      rw [hgrad]
    change Tendsto (fun n => eLpNorm _ p (volumeOn U)) atTop (𝓝 0)
    exact ht.congr (fun n => (he n).symm)

end IsotropicDrift.Foundations.Bogovskii
