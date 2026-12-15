/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonForms.NewtonHessian
public import IsotropicDrift.Foundations.NewtonGreen.Fundamental
import IsotropicDrift.Foundations.NewtonGreen.Distribution
import IsotropicDrift.Foundations.Potentials.Riesz
import IsotropicDrift.Foundations.Potentials.Kernel
import Mathlib.MeasureTheory.Group.Prod

/-!
# The Newtonian potential on `ℝ^d`

Support for the proof step `l.rough#localize` (Section 6): for `d ≥ 3` and an
integrable source `h` supported in a ball, the Newtonian potential `Φ = Γ * h`
(`graphNodeBNewtonPotential`) is locally integrable, has the locally integrable weak gradient
`DΦ = ∫ ∇Γ(· - y) h(y) dy` (`NewtonForms.newtonPotentialDeriv`), satisfies `-ΔΦ = h` weakly
on `ℝ^d`, and by the Hardy–Littlewood–Sobolev inequality `∇Φ ∈ L^{dq/(d-q)}` when
`h ∈ L^q`, `1 < q < d`.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Foundations IsotropicDrift.Foundations.NewtonGreen
  IsotropicDrift.Foundations.NewtonForms

variable {d : ℕ}

/-- The Newtonian potential `Φ(x) = ∫ Γ(x - y) h(y) dy` of a scalar source, with the
fundamental solution `Γ` of `-Δ`. -/
@[expose] noncomputable def graphNodeBNewtonPotential (h : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ y, fundamental (x - y) * h y

/-- The integrability on the product used for every interchange of integrals: a locally
integrable kernel, an integrable source with bounded support and a continuous compactly
supported weight. -/
private theorem graphNodeB_integrable_kernel_prod {k h χ : Vec d → ℝ}
    (hk : LocallyIntegrable k volume) (hh : Integrable h volume) {ρ : ℝ}
    (hs : ∀ y, ρ < ‖y‖ → h y = 0) (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    Integrable (fun w : Vec d × Vec d => k (w.1 - w.2) * h w.2 * χ w.1)
      (volume.prod volume) := by
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := hχ.bounded_above_of_compact_support hχc
  let K : Set (Vec d) := Metric.closedBall 0 (R + ρ)
  have hK : Integrable (K.indicator k) volume :=
    (hk.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have hmp : MeasurePreserving (fun w : Vec d × Vec d => (w.1 - w.2, w.2))
      (volume.prod volume) (volume.prod volume) :=
    measurePreserving_sub_prod volume volume
  have hbase : Integrable (fun w : Vec d × Vec d =>
      K.indicator k w.1 * h w.2 * χ (w.1 + w.2)) (volume.prod volume) := by
    refine (hK.mul_prod hh).mul_bdd (c := M) ?_ (Eventually.of_forall fun w => hM _)
    exact (hχ.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
  have hcomp := hmp.integrable_comp_of_integrable hbase
  refine hcomp.congr (Eventually.of_forall fun w => ?_)
  change K.indicator k (w.1 - w.2) * h w.2 * χ (w.1 - w.2 + w.2) = _
  rw [sub_add_cancel]
  by_cases h2 : h w.2 = 0
  · simp [h2]
  by_cases h1 : χ w.1 = 0
  · simp [h1]
  have hy : ‖w.2‖ ≤ ρ := le_of_not_gt fun hc => h2 (hs _ hc)
  have hx : ‖w.1‖ ≤ R := by
    have := hR (subset_tsupport χ (Function.mem_support.mpr h1))
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hz : w.1 - w.2 ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_sub_le _ _).trans (add_le_add hx hy)
  rw [indicator_of_mem hz]

/-- Integrability of `x ↦ (∫ k(x - y) h(y) dy) χ(x)` and the interchange of the integrals. -/
private theorem graphNodeB_kernel_swap {k h χ : Vec d → ℝ}
    (hk : LocallyIntegrable k volume) (hh : Integrable h volume) {ρ : ℝ}
    (hs : ∀ y, ρ < ‖y‖ → h y = 0) (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    Integrable (fun x => (∫ y, k (x - y) * h y) * χ x) volume ∧
      ∫ x, (∫ y, k (x - y) * h y) * χ x = ∫ y, h y * ∫ x, k (x - y) * χ x := by
  have hp := graphNodeB_integrable_kernel_prod hk hh hs hχ hχc
  have h1 : (fun x => (∫ y, k (x - y) * h y) * χ x) =
      fun x => ∫ y, k (x - y) * h y * χ x := by
    funext x
    rw [integral_mul_const]
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact hp.integral_prod_left
  · rw [h1, integral_integral_swap hp]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change ∫ x, k (x - y) * h y * χ x = h y * ∫ x, k (x - y) * χ x
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- A function which gives integrable products with every continuous compactly supported weight
is locally integrable. -/
private theorem graphNodeB_locallyIntegrable_of_weights {f : Vec d → ℝ}
    (h : ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ →
      Integrable (fun x => f x * χ x) volume) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨χ, h1, -, hc, -⟩ := exists_continuous_one_zero_of_isCompact hK
    (isClosed_empty (X := Vec d)) (disjoint_empty K)
  have h2 := (h χ χ.continuous hc).integrableOn (s := K)
  refine h2.congr_fun (fun x hx => ?_) hK.measurableSet
  change f x * χ x = f x
  rw [h1 hx, Pi.one_apply, mul_one]

private theorem graphNodeB_abs_newtonKernel_le (z : Vec d) (i : Fin d) :
    |newtonKernel z i| ≤ (1 / ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal)) *
      rieszKernelOne d z := by
  set V : ℝ := (volume (euclideanBall (0 : Vec d) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hc : 0 ≤ 1 / ((d : ℝ) * V) := div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hV0)
  have hn := vecEuclideanNorm_nonneg z
  rcases hn.eq_or_lt with h0 | hpos
  · have hz : z = 0 := vecEuclideanNorm_eq_zero_iff.mp h0.symm
    have : newtonKernel z i = 0 := by
      unfold newtonKernel
      rw [hz]
      simp
    rw [this, abs_zero]
    exact mul_nonneg hc (Real.rpow_nonneg hn _)
  have hzi : |z i| ≤ vecEuclideanNorm z := by
    rw [vecEuclideanNorm, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sq_apply_le_vecNormSq z i)
  have hpow : rieszKernelOne d z = vecEuclideanNorm z * (vecEuclideanNorm z ^ d)⁻¹ := by
    unfold rieszKernelOne
    rw [Real.rpow_sub hpos, Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv]
  have hK : newtonKernel z i = 1 / ((d : ℝ) * V) * (z i * (vecEuclideanNorm z ^ d)⁻¹) := by
    unfold newtonKernel
    rw [← hV, Pi.smul_apply, smul_eq_mul, one_div_mul_eq_div, div_mul_eq_div_div,
      ← one_div_mul_eq_div ((d : ℝ) * V)]
    ring
  have hinv : 0 ≤ (vecEuclideanNorm z ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hn _)
  rw [hK, hpow, abs_mul, abs_of_nonneg hc, abs_mul, abs_of_nonneg hinv]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzi hinv) hc

private theorem graphNodeB_measurable_newtonKernel (i : Fin d) :
    Measurable fun z : Vec d => newtonKernel z i := by
  unfold newtonKernel
  exact ((measurable_const.div (measurable_const.mul
    (measurable_vecEuclideanNorm.pow_const _))).mul (measurable_pi_apply i))

private theorem graphNodeB_locallyIntegrable_newtonKernel (hd : 3 ≤ d) (i : Fin d) :
    LocallyIntegrable (fun z : Vec d => newtonKernel z i) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_ball_lt 0 0
  obtain ⟨C, -, hC⟩ := Potentials.exists_memLp_truncated_rieszKernelOne d (by omega)
    (p := 1) one_pos (by linarith only)
  have hsub : K ⊆ euclideanBall (0 : Vec d) (Real.sqrt d * R + 1) := by
    intro x hx
    have h1 := hR hx
    rw [Metric.mem_ball, dist_zero_right] at h1
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity), sub_zero]
    have h2 : vecEuclideanNorm x ≤ Real.sqrt d * ‖x‖ := by
      rw [vecEuclideanNorm, ← Real.sqrt_sq (norm_nonneg x),
        ← Real.sqrt_mul (Nat.cast_nonneg d)]
      refine Real.sqrt_le_sqrt ?_
      rw [vecNormSq_eq_sum_sq]
      refine (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        show x j ^ 2 ≤ ‖x‖ ^ 2 from ?_).trans_eq (by simp)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x j) 2
    exact (h2.trans (mul_le_mul_of_nonneg_left h1.le (Real.sqrt_nonneg _))).trans_lt
      (lt_add_one _)
  have hI := (hC (Real.sqrt d * R + 1) (by positivity)).1
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable,
    integrable_indicator_iff (measurableSet_euclideanBall _ _)] at hI
  refine Integrable.mono' ((hI.mono_set hsub).const_mul
    (1 / ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal)))
    (graphNodeB_measurable_newtonKernel i).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact graphNodeB_abs_newtonKernel_le z i

/-- **The Newtonian potential solves `-ΔΦ = h`.**  For an integrable source with bounded
support: `Φ` and its gradient `∇Φ = ∫ ∇Γ(· - y) h(y) dy` are locally integrable, `∇Φ` is the
weak gradient of `Φ`, and `∫ ∇Φ · ∇φ = ∫ h φ` for every test function `φ` on `ℝ^d`. -/
theorem graphNodeB_newtonPotential_weak (hd : 3 ≤ d) {h : Vec d → ℝ} (hh : Integrable h volume)
    {ρ : ℝ} (hs : ∀ y, ρ < ‖y‖ → h y = 0) :
    LocallyIntegrable (graphNodeBNewtonPotential h) volume ∧
      (∀ i, LocallyIntegrable (newtonPotentialDeriv i h) volume) ∧
      HasWeakGradientOn univ (graphNodeBNewtonPotential h)
        (fun x i => newtonPotentialDeriv i h x) ∧
      ∀ φ : WeakTestFunction (univ : Set (Vec d)),
        Integrable (fun x => vecDot (fun i => newtonPotentialDeriv i h x) (φ.grad x)) volume ∧
          ∫ x, vecDot (fun i => newtonPotentialDeriv i h x) (φ.grad x) =
            ∫ x, h x * φ x := by
  have hG := locallyIntegrable_fundamental (d := d) hd
  have hΦw : ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ →
      Integrable (fun x => graphNodeBNewtonPotential h x * χ x) volume := fun χ hχ hχc =>
    (graphNodeB_kernel_swap hG hh hs hχ hχc).1
  have hDw : ∀ (i : Fin d) (χ : Vec d → ℝ), Continuous χ → HasCompactSupport χ →
      Integrable (fun x => newtonPotentialDeriv i h x * χ x) volume := fun i χ hχ hχc => by
    have h1 := (graphNodeB_kernel_swap (graphNodeB_locallyIntegrable_newtonKernel hd i)
      hh hs hχ hχc).1.neg
    refine h1.congr (Eventually.of_forall fun x => ?_)
    change -((∫ y, newtonKernel (x - y) i * h y) * χ x) = newtonPotentialDeriv i h x * χ x
    unfold newtonPotentialDeriv
    rw [neg_mul]
  -- the weak derivative identity against smooth compactly supported functions
  have hweak : ∀ (i : Fin d) (f : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∫ x, graphNodeBNewtonPotential h x * euclideanCoordDeriv i f x =
        -∫ x, newtonPotentialDeriv i h x * f x := by
    intro i f hf hfc
    have hDf : Continuous (euclideanCoordDeriv i f) :=
      (contDiff_euclideanCoordDeriv hf i).continuous
    have hDfc : HasCompactSupport (euclideanCoordDeriv i f) :=
      hasCompactSupport_euclideanCoordDeriv hfc i
    have h1 := (graphNodeB_kernel_swap hG hh hs hDf hDfc).2
    have h2 := (graphNodeB_kernel_swap (graphNodeB_locallyIntegrable_newtonKernel hd i) hh hs
      hf.continuous hfc).2
    have h3 : ∫ y, h y * ∫ x, fundamental (x - y) * euclideanCoordDeriv i f x =
        ∫ y, h y * ∫ x, newtonKernel (x - y) i * f x :=
      integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only
        rw [integral_fundamental_coordDeriv hd hf hfc y i])
    change ∫ x, (∫ y, fundamental (x - y) * h y) * euclideanCoordDeriv i f x = _
    rw [h1, h3, ← h2, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (∫ y, newtonKernel (x - y) i * h y) * f x = -(newtonPotentialDeriv i h x * f x)
    unfold newtonPotentialDeriv
    rw [neg_mul, neg_neg]
  refine ⟨graphNodeB_locallyIntegrable_of_weights hΦw,
    fun i => graphNodeB_locallyIntegrable_of_weights (hDw i), fun i => ?_, fun φ => ?_⟩
  · intro f hf hfc _
    simp only [Measure.restrict_univ]
    exact hweak i f hf hfc
  have hint (i : Fin d) : Integrable (fun x => newtonPotentialDeriv i h x * φ.grad x i)
      volume :=
    hDw i _ ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (basisVec i))
  refine ⟨integrable_finsetSum _ fun i _ => hint i, ?_⟩
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ.toFun := φ.contDiff
  -- move one derivative onto the test function in each coordinate
  have hcoord (i : Fin d) : ∫ x, newtonPotentialDeriv i h x * φ.grad x i =
      -∫ x, graphNodeBNewtonPotential h x * euclideanCoordSecondDeriv i i φ.toFun x := by
    have h1 := hweak i (euclideanCoordDeriv i φ.toFun) (contDiff_euclideanCoordDeriv hφ i)
      (hasCompactSupport_euclideanCoordDeriv φ.hasCompactSupport i)
    change ∫ x, graphNodeBNewtonPotential h x * euclideanCoordSecondDeriv i i φ.toFun x =
      -∫ x, newtonPotentialDeriv i h x * φ.grad x i at h1
    rw [h1, neg_neg]
  have hsecond (i : Fin d) : Integrable (fun x => graphNodeBNewtonPotential h x *
      euclideanCoordSecondDeriv i i φ.toFun x) volume :=
    hΦw _ (contDiff_euclideanCoordSecondDeriv hφ i i).continuous
      (hasCompactSupport_euclideanCoordDeriv
        (hasCompactSupport_euclideanCoordDeriv φ.hasCompactSupport i) i)
  have hlap : ∫ x, vecDot (fun i => newtonPotentialDeriv i h x) (φ.grad x) =
      ∫ x, graphNodeBNewtonPotential h x * (-euclideanCoordLaplacian φ.toFun x) := by
    unfold vecDot
    rw [integral_finsetSum _ fun i _ => hint i]
    simp only [hcoord]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => hsecond i, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change -(∑ i, graphNodeBNewtonPotential h x * euclideanCoordSecondDeriv i i φ.toFun x) =
      graphNodeBNewtonPotential h x * -(∑ i, euclideanCoordSecondDeriv i i φ.toFun x)
    rw [← Finset.mul_sum, mul_neg]
  have hsw := (graphNodeB_kernel_swap hG hh hs (continuous_neg_laplacian hφ)
    (hasCompactSupport_neg_laplacian φ.hasCompactSupport)).2
  rw [hlap]
  change ∫ x, (∫ y, fundamental (x - y) * h y) * -euclideanCoordLaplacian φ.toFun x = _
  rw [hsw]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hrep : ∫ x, fundamental (x - y) * -euclideanCoordLaplacian φ.toFun x = φ.toFun y := by
    rw [← integral_fundamental_neg_laplacian hd hφ φ.hasCompactSupport y]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← neg_sub y x, fundamental_neg]
  change h y * ∫ x, fundamental (x - y) * -euclideanCoordLaplacian φ.toFun x = h y * φ.toFun y
  rw [hrep]

/-- **Hardy–Littlewood–Sobolev for the Newtonian gradient** (Section 6): if
`h ∈ L^q(ℝ^d)` with `1 < q < d`, then `∇Φ ∈ L^{dq/(d-q)}`. -/
theorem graphNodeB_newtonPotential_grad_memLp (hd : 3 ≤ d) {q : ℝ} (hq : 1 < q) (hqd : q < d)
    {h : Vec d → ℝ} (hh : MemLp h (ENNReal.ofReal q) volume) (hint : Integrable h volume)
    {ρ : ℝ} (hs : ∀ y, ρ < ‖y‖ → h y = 0) (i : Fin d) :
    MemLp (newtonPotentialDeriv i h) (ENNReal.ofReal (d * q / (d - q))) volume := by
  obtain ⟨C, -, hC⟩ := Potentials.exists_memLp_rieszPotentialOne d (by omega) hq hqd
  have habs : MemLp (fun y => |h y|) (ENNReal.ofReal q) volume := by
    simpa only [Real.norm_eq_abs] using hh.norm
  obtain ⟨hae, hp, -⟩ := hC habs
  set c : ℝ := 1 / ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal) with hc
  have hDloc := (graphNodeB_newtonPotential_weak hd hint hs).2.1 i
  refine (hp.const_mul c).mono hDloc.aestronglyMeasurable ?_
  filter_upwards [hae] with x hx
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  have hpot : 0 ≤ rieszPotentialOne (fun y => |h y|) x :=
    integral_nonneg fun y => mul_nonneg
      (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _) (abs_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc0 hpot)]
  unfold newtonPotentialDeriv rieszPotentialOne
  rw [abs_neg, ← integral_const_mul]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le (hx.const_mul c)
    (Eventually.of_forall fun y => ?_))
  rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (graphNodeB_abs_newtonKernel_le (x - y) i) (abs_nonneg _)

end IsotropicDrift.GraphNodesB

end
