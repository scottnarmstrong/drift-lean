/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.DistributionMollify
public import PDEFoundation.PDE.HarmonicWeylConvergence

/-!
# Weyl's lemma for locally integrable fields on a ball

This adapts EllipticRegularityLean's `exists_harmonicWeylRepresentative` for the initial
regularity of the derivatives in the Neumann problem.
-/

public section

open MeasureTheory PDE Filter
open scoped Topology

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

/-- Weyl's lemma on a round ball: an integrable distributionally harmonic function has a smooth
representative that agrees with all sufficiently small
interior mollifications and with the original function almost everywhere. -/
theorem exists_distributionWeylRepresentative
    (hd : 0 < d) {x₀ : Vec d} {r : ℝ} (hr : 0 < r)
    {u : Vec d → ℝ} (hu : LocallyIntegrable (Set.indicator (euclideanBall x₀ r) u) volume)
    (hsol : IsDistributionallyHarmonicOn (euclideanBall x₀ r) u) :
    ∃ v : Vec d → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall x₀ r) ∧
      (∀ᵐ y ∂volumeOn (euclideanBall x₀ r), v y = u y) ∧
      (∀ y ∈ euclideanBall x₀ r, ∀ δ : ℝ, 0 < δ →
        2 * δ < r - vecEuclideanNorm (y - x₀) → v y = distributionMollify (euclideanBall x₀ r) u δ y) := by
  classical
  let U := euclideanBall x₀ r
  let m : Vec d → ℝ := fun y => r - vecEuclideanNorm (y - x₀)
  let η : Vec d → ℝ := fun y => m y / 4
  let v : Vec d → ℝ := fun y => if y ∈ U then distributionMollify U u (η y) y else 0
  have hU : IsOpen U := isOpen_euclideanBall x₀ r
  have hmargin {y : Vec d} (hy : y ∈ U) : 0 < m y := by
    have hynorm := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hy
    dsimp [m]
    linarith
  have hη {y : Vec d} (hy : y ∈ U) : 0 < η y := by
    dsimp [η]
    linarith [hmargin hy]
  have hvalue : ∀ y ∈ U, ∀ δ : ℝ, 0 < δ → 2 * δ < m y →
      v y = distributionMollify (euclideanBall x₀ r) u δ y := by
    intro y hy δ hδ hδm
    have hηm : η y + δ < m y := by
      dsimp [η]
      have hm := hmargin hy
      linarith
    simpa [v, hy] using
      (distributionMollify_eq_of_scales hd hr (hη hy) hδ hu hsol hηm)
  have hlocal (y : Vec d) (hy : y ∈ U) :
      ∃ ρ : ℝ, 0 < ρ ∧
        Set.EqOn v (distributionMollify U u (η y)) (euclideanBall y ρ) := by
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
    have hev : v =ᶠ[𝓝 y] distributionMollify U u (η y) := by
      filter_upwards [(isOpen_euclideanBall y ρ).mem_nhds
        (center_mem_euclideanBall y hρ)] with z hz
      exact heq hz
    exact ((contDiff_distributionMollify hu (hη hy)).contDiffAt).congr_of_eventuallyEq hev
  have hae := ae_tendsto_harmonicKernelScaled_convolution_of_locallyIntegrable hu
  have haeeq : ∀ᵐ y ∂volumeOn U, v y = u y := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hU.measurableSet]
      with y hlim hy
    have hevent : (fun δ : ℝ => distributionMollify (euclideanBall x₀ r) u δ y) =ᶠ[𝓝[>] 0]
        (fun _ => v y) := by
      have hthreshold : 0 < m y / 2 := by linarith [hmargin hy]
      have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < m y / 2 :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
          (Iio_mem_nhds hthreshold)
      filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hδsmall
      exact (hvalue y hy δ hδ (by linarith)).symm
    have hlimv : Tendsto (fun δ : ℝ => distributionMollify (euclideanBall x₀ r) u δ y)
        (𝓝[>] 0) (𝓝 (v y)) :=
      Tendsto.congr' hevent.symm tendsto_const_nhds
    have hlimu : Tendsto (fun δ : ℝ => distributionMollify (euclideanBall x₀ r) u δ y)
        (𝓝[>] 0) (𝓝 (Set.indicator U u y)) := by
      simpa only [distributionMollify] using hlim
    have hvu : v y = Set.indicator U u y :=
      tendsto_nhds_unique hlimv hlimu
    simpa [Set.indicator_of_mem hy] using hvu
  exact ⟨v, hsmooth, haeeq, hvalue⟩

end IsotropicDrift.Foundations.Neumann
