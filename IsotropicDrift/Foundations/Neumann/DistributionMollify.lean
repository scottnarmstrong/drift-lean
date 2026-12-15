/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.HarmonicWeylConsistency

/-!
# Distributionally harmonic scalar fields

The (W^{2,p}) estimate in the Neumann problem is applied to a coordinate derivative
that is initially only integrable. This generalizes the harmonic
mollification lemmas from EllipticRegularityLean's `HarmonicMollified` and
`HarmonicWeylConsistency` to this setting.
-/

@[expose] public section

open MeasureTheory PDE
open scoped Convolution

namespace IsotropicDrift.Foundations.Neumann

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

/-- The distributional Laplacian vanishes on all smooth compact tests. -/
def IsDistributionallyHarmonicOn (U : Set (Vec d)) (u : Vec d → ℝ) : Prop :=
  ∀ φ : WeakTestFunction U, (∫ x in U, u x * euclideanCoordLaplacian φ.toFun x) = 0

/-- Convolution of the zero-extended field with the normalized round kernel. -/
def distributionMollify (U : Set (Vec d)) (u : Vec d → ℝ) (δ : ℝ) : Vec d → ℝ :=
  harmonicKernelScaled δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Set.indicator U u

/-- Local integrability of the zero extension suffices for smooth mollification. -/
theorem contDiff_distributionMollify {u : Vec d → ℝ}
    (hu : LocallyIntegrable (Set.indicator U u) volume) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (distributionMollify U u δ) :=
  HasCompactSupport.contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (harmonicKernelScaled_hasCompactSupport hδ)
    (harmonicKernelScaled_smooth δ) hu

/-- The mollifier tests distributional harmonicity at interior points. -/
theorem euclideanCoordLaplacian_distributionMollify_eq_zero (hU : IsOpen U)
    {u : Vec d → ℝ} (hu : LocallyIntegrable (Set.indicator U u) volume)
    (hsol : IsDistributionallyHarmonicOn U u) {x : Vec d} {δ : ℝ} (hδ : 0 < δ)
    (hball : euclideanBall x δ ⊆ U) :
    euclideanCoordLaplacian (distributionMollify U u δ) x = 0 := by
  let K : Vec d → ℝ := harmonicKernelScaled δ
  let ψ : Vec d → ℝ := fun y => K (x - y)
  have hK := harmonicKernelScaled_smooth (d := d) δ
  have hKc := harmonicKernelScaled_hasCompactSupport (d := d) hδ
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hK.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hKc.comp_homeomorph (Homeomorph.subLeft x)
  have hweak := hsol ⟨ψ, hψ, hψc, (tsupport_reflected_harmonicKernelScaled_subset hδ).trans hball⟩
  have hzero : (∫ y in U, u y * euclideanCoordLaplacian K (x - y)) = 0 := by
    refine Eq.trans ?_ hweak
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    congr 1
    exact (euclideanCoordLaplacian_comp_const_sub hK x y).symm
  unfold distributionMollify
  rw [euclideanCoordLaplacian_convolution_left hKc hK hu, MeasureTheory.convolution_def]
  simpa using
    (integral_mul_indicator_const_sub_eq_setIntegral hU.measurableSet x
      (euclideanCoordLaplacian K) u).trans hzero

private theorem euclideanBall_subset_ball_of_margin
    {x₀ x y : Vec d} {r δ R : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hR : 0 < R)
    (hmargin : δ + R < r - vecEuclideanNorm (x - x₀))
    (hy : y ∈ euclideanBall x R) :
    euclideanBall y δ ⊆ euclideanBall x₀ r := by
  have hyx := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
  apply euclideanBall_subset_of_center_norm_add_le hδ hr
  have hdecomp : y - x₀ = (y - x) + (x - x₀) := by abel
  have hnorm : vecEuclideanNorm (y - x₀) ≤
      vecEuclideanNorm (y - x) + vecEuclideanNorm (x - x₀) := by
    rw [hdecomp]
    exact vecEuclideanNorm_add_le _ _
  linarith

/-- A fixed-scale mollification is harmonic on every ball whose radius plus
its smoothing scale fits strictly inside the original round ball. -/
private theorem euclideanCoordLaplacian_distributionMollify_on_innerBall
    {x₀ x : Vec d} {r δ R : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hR : 0 < R)
    {u : Vec d → ℝ} (hu : LocallyIntegrable (Set.indicator (euclideanBall x₀ r) u) volume)
    (hsol : IsDistributionallyHarmonicOn (euclideanBall x₀ r) u)
    (hmargin : δ + R < r - vecEuclideanNorm (x - x₀)) :
    ∀ y ∈ euclideanBall x R,
      euclideanCoordLaplacian (distributionMollify (euclideanBall x₀ r) u δ) y = 0 := by
  intro y hy
  exact euclideanCoordLaplacian_distributionMollify_eq_zero
    (isOpen_euclideanBall x₀ r) hu hsol hδ
    (euclideanBall_subset_ball_of_margin hr hδ hR hmargin hy)

/-- At an interior point, any two sufficiently small positive smoothing
scales give the same harmonic mollification. -/
theorem distributionMollify_eq_of_scales
    (hd : 0 < d) {x₀ x : Vec d} {r δ ε : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hε : 0 < ε)
    {u : Vec d → ℝ} (hu : LocallyIntegrable (Set.indicator (euclideanBall x₀ r) u) volume)
    (hsol : IsDistributionallyHarmonicOn (euclideanBall x₀ r) u)
    (hmargin : δ + ε < r - vecEuclideanNorm (x - x₀)) :
    distributionMollify (euclideanBall x₀ r) u δ x = distributionMollify (euclideanBall x₀ r) u ε x := by
  let m : ℝ := r - vecEuclideanNorm (x - x₀)
  let Rδ : ℝ := (ε + (m - δ)) / 2
  let Rε : ℝ := (δ + (m - ε)) / 2
  have hRδ : 0 < Rδ := by dsimp [Rδ, m]; linarith
  have hRε : 0 < Rε := by dsimp [Rε, m]; linarith
  have hεRδ : ε < Rδ := by dsimp [Rδ, m]; linarith
  have hδRε : δ < Rε := by dsimp [Rε, m]; linarith
  have hδmargin : δ + Rδ < m := by dsimp [Rδ, m]; linarith
  have hεmargin : ε + Rε < m := by dsimp [Rε, m]; linarith
  have hδsmooth := contDiff_distributionMollify hu hδ
  have hεsmooth := contDiff_distributionMollify hu hε
  have hδharm : ∀ y ∈ euclideanBall x Rδ,
      euclideanCoordLaplacian (distributionMollify (euclideanBall x₀ r) u δ) y = 0 :=
    euclideanCoordLaplacian_distributionMollify_on_innerBall hr hδ hRδ hu hsol hδmargin
  have hεharm : ∀ y ∈ euclideanBall x Rε,
      euclideanCoordLaplacian (distributionMollify (euclideanBall x₀ r) u ε) y = 0 :=
    euclideanCoordLaplacian_distributionMollify_on_innerBall hr hε hRε hu hsol hεmargin
  have hrepδ :
      (harmonicKernelScaled ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        distributionMollify (euclideanBall x₀ r) u δ) x = distributionMollify (euclideanBall x₀ r) u δ x := by
    simpa [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply] using
      (integral_harmonicKernelScaled_mul_eq_of_harmonicOn hd
        hδsmooth.contDiffOn hδharm hε hεRδ)
  have hrepε :
      (harmonicKernelScaled δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        distributionMollify (euclideanBall x₀ r) u ε) x = distributionMollify (euclideanBall x₀ r) u ε x := by
    simpa [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply] using
      (integral_harmonicKernelScaled_mul_eq_of_harmonicOn hd
        hεsmooth.contDiffOn hεharm hδ hδRε)
  calc
    distributionMollify (euclideanBall x₀ r) u δ x =
        (harmonicKernelScaled ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          distributionMollify (euclideanBall x₀ r) u δ) x := hrepδ.symm
    _ = (harmonicKernelScaled δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          distributionMollify (euclideanBall x₀ r) u ε) x := by
            exact harmonicScalarConvolution_double_comm
              (harmonicKernelScaled_hasCompactSupport hε)
              (harmonicKernelScaled_smooth ε).continuous
              (harmonicKernelScaled_hasCompactSupport hδ)
              (harmonicKernelScaled_smooth δ).continuous hu x
    _ = distributionMollify (euclideanBall x₀ r) u ε x := hrepε

end

end IsotropicDrift.Foundations.Neumann
