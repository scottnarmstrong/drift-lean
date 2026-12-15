/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scaling.Harmonic

/-! # Distributional Weyl lemma (Section 5 of an earlier version)

The projection onto the harmonic subspace starts with L² representatives.
The proof adapts EllipticRegularityLean's `PDE.harmonicMollify_eq_of_scales` and
`PDE.exists_harmonicWeylRepresentative` to test the distributional Laplacian
before any weak gradient has been chosen.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE MeasureTheory Filter
open scoped ENNReal Convolution Topology

noncomputable section

variable {d : ℕ}

/-- A vanishing Laplacian in the distributional sense on an open set. -/
def IsDistributionallyHarmonicOn (U : Set (Vec d)) (u : Vec d → ℝ) : Prop :=
  ∀ φ : WeakTestFunction U, ∫ x in U, u x * euclideanCoordLaplacian φ.toFun x = 0

private noncomputable def mollify (U : Set (Vec d)) (u : Vec d → ℝ) (δ : ℝ) :
    Vec d → ℝ :=
  harmonicKernelScaled δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Set.indicator U u

private theorem contDiff_mollify {U : Set (Vec d)} {u : Vec d → ℝ}
    (hg : LocallyIntegrable (Set.indicator U u) volume) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify U u δ) :=
  HasCompactSupport.contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (harmonicKernelScaled_hasCompactSupport hδ)
    (harmonicKernelScaled_smooth δ) hg

private theorem laplacian_mollify_eq_zero {U : Set (Vec d)} {u : Vec d → ℝ}
    (hU : IsOpen U) (hsol : IsDistributionallyHarmonicOn U u)
    (hg : LocallyIntegrable (Set.indicator U u) volume) {δ : ℝ} (hδ : 0 < δ)
    {x : Vec d} (hsub : euclideanBall x δ ⊆ U) :
    euclideanCoordLaplacian (mollify U u δ) x = 0 := by
  let K : Vec d → ℝ := harmonicKernelScaled δ
  let ψ : Vec d → ℝ := fun y => K (x - y)
  have hK : ContDiff ℝ (⊤ : ℕ∞) K := harmonicKernelScaled_smooth δ
  have hKc : HasCompactSupport K := harmonicKernelScaled_hasCompactSupport hδ
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hK.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hKc.comp_homeomorph (Homeomorph.subLeft x)
  have hψs : tsupport ψ ⊆ U := (tsupport_reflected_harmonicKernelScaled_subset hδ).trans hsub
  have hzero := hsol ⟨ψ, hψ, hψc, hψs⟩
  have hzero' : ∫ y in U, u y * euclideanCoordLaplacian K (x - y) = 0 := by
    refine (setIntegral_congr_fun hU.measurableSet fun y _ => ?_).trans hzero
    congr 1
    exact (euclideanCoordLaplacian_comp_const_sub hK x y).symm
  change euclideanCoordLaplacian
    (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Set.indicator U u) x = 0
  rw [euclideanCoordLaplacian_convolution_left hKc hK hg, convolution_def]
  simpa using
    (integral_mul_indicator_const_sub_eq_setIntegral hU.measurableSet x
      (euclideanCoordLaplacian K) u).trans hzero'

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
private theorem laplacian_mollify_on_innerBall
    {x₀ x : Vec d} {r δ R : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hR : 0 < R)
    {u : Vec d → ℝ}
    (hsol : IsDistributionallyHarmonicOn (euclideanBall x₀ r) u)
    (hg : LocallyIntegrable (Set.indicator (euclideanBall x₀ r) u) volume)
    (hmargin : δ + R < r - vecEuclideanNorm (x - x₀)) :
    ∀ y ∈ euclideanBall x R,
      euclideanCoordLaplacian (mollify (euclideanBall x₀ r) u δ) y = 0 := by
  intro y hy
  exact laplacian_mollify_eq_zero (isOpen_euclideanBall x₀ r) hsol hg hδ
    (euclideanBall_subset_ball_of_margin hr hδ hR hmargin hy)

/-- At an interior point, any two sufficiently small positive smoothing
scales give the same harmonic mollification. -/
private theorem mollify_eq_of_scales
    (hd : 0 < d) {x₀ x : Vec d} {r δ ε : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hε : 0 < ε)
    {u : Vec d → ℝ}
    (hsol : IsDistributionallyHarmonicOn (euclideanBall x₀ r) u)
    (hg : LocallyIntegrable (Set.indicator (euclideanBall x₀ r) u) volume)
    (hmargin : δ + ε < r - vecEuclideanNorm (x - x₀)) :
    mollify (euclideanBall x₀ r) u δ x = mollify (euclideanBall x₀ r) u ε x := by
  let m : ℝ := r - vecEuclideanNorm (x - x₀)
  let Rδ : ℝ := (ε + (m - δ)) / 2
  let Rε : ℝ := (δ + (m - ε)) / 2
  have hRδ : 0 < Rδ := by dsimp [Rδ, m]; linarith
  have hRε : 0 < Rε := by dsimp [Rε, m]; linarith
  have hεRδ : ε < Rδ := by dsimp [Rδ, m]; linarith
  have hδRε : δ < Rε := by dsimp [Rε, m]; linarith
  have hδmargin : δ + Rδ < m := by dsimp [Rδ, m]; linarith
  have hεmargin : ε + Rε < m := by dsimp [Rε, m]; linarith
  have hδsmooth := contDiff_mollify hg hδ
  have hεsmooth := contDiff_mollify hg hε
  have hδharm : ∀ y ∈ euclideanBall x Rδ,
      euclideanCoordLaplacian (mollify (euclideanBall x₀ r) u δ) y = 0 :=
    laplacian_mollify_on_innerBall hr hδ hRδ hsol hg hδmargin
  have hεharm : ∀ y ∈ euclideanBall x Rε,
      euclideanCoordLaplacian (mollify (euclideanBall x₀ r) u ε) y = 0 :=
    laplacian_mollify_on_innerBall hr hε hRε hsol hg hεmargin
  have hrepδ :
      (harmonicKernelScaled ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        mollify (euclideanBall x₀ r) u δ) x = mollify (euclideanBall x₀ r) u δ x := by
    simpa only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      (integral_harmonicKernelScaled_mul_eq_of_harmonicOn hd
        hδsmooth.contDiffOn hδharm hε hεRδ)
  have hrepε :
      (harmonicKernelScaled δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        mollify (euclideanBall x₀ r) u ε) x = mollify (euclideanBall x₀ r) u ε x := by
    simpa only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      (integral_harmonicKernelScaled_mul_eq_of_harmonicOn hd
        hεsmooth.contDiffOn hεharm hδ hδRε)
  calc
    mollify (euclideanBall x₀ r) u δ x =
        (harmonicKernelScaled ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          mollify (euclideanBall x₀ r) u δ) x := hrepδ.symm
    _ = (harmonicKernelScaled δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          mollify (euclideanBall x₀ r) u ε) x := by
            exact harmonicScalarConvolution_double_comm
              (harmonicKernelScaled_hasCompactSupport hε)
              (harmonicKernelScaled_smooth ε).continuous
              (harmonicKernelScaled_hasCompactSupport hδ)
              (harmonicKernelScaled_smooth δ).continuous hg x
    _ = mollify (euclideanBall x₀ r) u ε x := hrepε


private theorem euclideanCoordLaplacian_eq_of_eqOn_open
    {f g : Vec d → ℝ} {U : Set (Vec d)} (hU : IsOpen U)
    (hfg : Set.EqOn f g U) {x : Vec d} (hx : x ∈ U) :
    euclideanCoordLaplacian f x = euclideanCoordLaplacian g x := by
  unfold euclideanCoordLaplacian
  apply Finset.sum_congr rfl
  intro i _
  unfold euclideanCoordSecondDeriv
  have hderiv : Set.EqOn (euclideanCoordDeriv i f) (euclideanCoordDeriv i g) U := by
    intro y hy
    unfold euclideanCoordDeriv
    have hev : f =ᶠ[𝓝 y] g := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hfg hz
    rw [hev.fderiv_eq]
  have hev : euclideanCoordDeriv i f =ᶠ[𝓝 x] euclideanCoordDeriv i g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hderiv hy
  exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i)) hev.fderiv_eq

/-- Weyl's lemma for L² data in the harmonic Bergman space construction.
The hypothesis tests the distributional Laplacian directly, using only the
value representative. -/
theorem exists_smooth_of_distributionallyHarmonicOn_ball
    (hd : 0 < d) {x₀ : Vec d} {r : ℝ} (hr : 0 < r)
    {u : Vec d → ℝ} (hu : MemLp u 2 (volumeOn (euclideanBall x₀ r)))
    (hsol : IsDistributionallyHarmonicOn (euclideanBall x₀ r) u) :
    ∃ v : Vec d → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall x₀ r) ∧
      (∀ y ∈ euclideanBall x₀ r, euclideanCoordLaplacian v y = 0) ∧
      v =ᵐ[volumeOn (euclideanBall x₀ r)] u := by
  classical
  let U := euclideanBall x₀ r
  let m : Vec d → ℝ := fun y => r - vecEuclideanNorm (y - x₀)
  let η : Vec d → ℝ := fun y => m y / 4
  let v : Vec d → ℝ := fun y => if y ∈ U then mollify U u (η y) y else 0
  have hU : IsOpen U := isOpen_euclideanBall x₀ r
  have hg : LocallyIntegrable (Set.indicator U u) volume := by
    have hmem : MemLp (Set.indicator U u) 2 volume := by
      rw [memLp_indicator_iff_restrict hU.measurableSet]
      exact hu
    exact hmem.locallyIntegrable (by norm_num)
  have hmargin {y : Vec d} (hy : y ∈ U) : 0 < m y := by
    have hynorm := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hy
    dsimp [m]
    linarith
  have hη {y : Vec d} (hy : y ∈ U) : 0 < η y := by
    dsimp [η]
    linarith [hmargin hy]
  have hvalue : ∀ y ∈ U, ∀ δ : ℝ, 0 < δ → 2 * δ < m y →
      v y = mollify U u δ y := by
    intro y hy δ hδ hδm
    have hηm : η y + δ < m y := by
      dsimp [η]
      have hm := hmargin hy
      linarith
    simpa [v, hy] using
      (mollify_eq_of_scales hd hr (hη hy) hδ hsol hg hηm)
  have hlocal (y : Vec d) (hy : y ∈ U) :
      ∃ ρ : ℝ, 0 < ρ ∧
        Set.EqOn v (mollify U u (η y)) (euclideanBall y ρ) := by
    let ρ : ℝ := m y / 8
    have hρ : 0 < ρ := by dsimp [ρ]; linarith [hmargin hy]
    refine ⟨ρ, hρ, ?_⟩
    intro z hz
    have hzy := (mem_euclideanBall_iff_vecEuclideanNorm_lt hρ).mp hz
    have hdecomp : z - x₀ = (z - y) + (y - x₀) := by abel
    have hnorm : vecEuclideanNorm (z - x₀) ≤
        vecEuclideanNorm (z - y) + vecEuclideanNorm (y - x₀) := by
      rw [hdecomp]
      exact vecEuclideanNorm_add_le _ _
    have hmz : m y - ρ < m z := by dsimp [m]; linarith
    have hzU : z ∈ U := by
      apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mpr
      dsimp [m, ρ] at hmz ⊢
      linarith [hmargin hy]
    apply hvalue z hzU (η y) (hη hy)
    dsimp [η, ρ] at hmz ⊢
    linarith [hmargin hy]
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) v U := by
    apply hU.contDiffOn_iff.mpr
    intro y hy
    obtain ⟨ρ, hρ, heq⟩ := hlocal y hy
    have hev : v =ᶠ[𝓝 y] mollify U u (η y) := by
      filter_upwards [(isOpen_euclideanBall y ρ).mem_nhds
        (center_mem_euclideanBall y hρ)] with z hz
      exact heq hz
    exact ((contDiff_mollify hg (hη hy)).contDiffAt).congr_of_eventuallyEq hev
  have hharm : ∀ y ∈ U, euclideanCoordLaplacian v y = 0 := by
    intro y hy
    obtain ⟨ρ, hρ, heq⟩ := hlocal y hy
    rw [euclideanCoordLaplacian_eq_of_eqOn_open
      (isOpen_euclideanBall y ρ) heq (center_mem_euclideanBall y hρ)]
    apply laplacian_mollify_eq_zero hU hsol hg (hη hy)
    have hηbound : η y + η y ≤ m y := by
      dsimp [η]
      linarith [hmargin hy]
    apply euclideanBall_subset_of_center_norm_add_le (hη hy) hr
    dsimp [m] at hηbound ⊢
    linarith [hη hy]
  have hae := ae_tendsto_harmonicKernelScaled_convolution_of_locallyIntegrable hg
  have haeeq : ∀ᵐ y ∂volumeOn U, v y = u y := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hU.measurableSet]
      with y hlim hy
    have hevent : (fun δ : ℝ => mollify U u δ y) =ᶠ[𝓝[>] 0]
        (fun _ => v y) := by
      have hthreshold : 0 < m y / 2 := by linarith [hmargin hy]
      have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < m y / 2 :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
          (Iio_mem_nhds hthreshold)
      filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hδsmall
      exact (hvalue y hy δ hδ (by linarith)).symm
    have hlimv : Tendsto (fun δ : ℝ => mollify U u δ y)
        (𝓝[>] 0) (𝓝 (v y)) :=
      Tendsto.congr' hevent.symm tendsto_const_nhds
    have hlimu : Tendsto (fun δ : ℝ => mollify U u δ y)
        (𝓝[>] 0) (𝓝 (Set.indicator U u y)) := by
      exact hlim
    have hvu : v y = Set.indicator U u y :=
      tendsto_nhds_unique hlimv hlimu
    simpa [Set.indicator_of_mem hy] using hvu
  exact ⟨v, hsmooth, hharm, haeeq⟩


end

end IsotropicDrift.Foundations.Scaling
