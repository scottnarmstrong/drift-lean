/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.GradientLocal
import IsotropicDrift.Foundations.GradientCore.GradientParameters
import IsotropicDrift.Foundations.GradientCore.ObstacleThresholds
import IsotropicDrift.Foundations.GradientCore.Cutoff
import IsotropicDrift.Foundations.GradientCore.LocalBall
import IsotropicDrift.Foundations.GoodLambda.Integration

/-! # The maximal moment on an admissible pair -/

public section

open PDE MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

private theorem sampled_density_integrable {U Z : Set (Vec d)}
    (hU : MeasurableSet U) (hZ : MeasurableSet Z) (hZU : Z ⊆ U) (u : H1Function U) :
    Integrable (fun y => vecNormSq (vecIndicator Z u.grad y)) volume := by
  have h := (vecIndicator_memVectorL2 hZ u.gradMemL2).memLp_vecEuclideanNorm.integrable_sq
  have hi : IntegrableOn (fun y => vecNormSq (vecIndicator Z u.grad y)) U := by
    simpa only [vecEuclideanNorm_sq, volumeOn, IntegrableOn] using h
  apply (hi.integrable_indicator hU).congr
  apply ae_of_all
  intro y
  classical
  by_cases hy : y ∈ U
  · rw [indicator_of_mem hy]
  · have hz : vecIndicator Z u.grad y = 0 := ite_eq_right (fun hz => hy (hZU hz))
    rw [indicator_of_notMem hy]
    change 0 = vecNormSq (vecIndicator Z u.grad y)
    rw [hz]
    simp [vecNormSq_eq_sum_sq]

private theorem local_high_forces_positive {f : Vec d → Vec d} {l : Vec d → ℝ≥0}
    {z : Vec d} {r : ℝ} (hr : 0 < r) (A lam : ℝ≥0)
    (hhigh : (A : ℝ≥0∞) * lam < truncatedBallMaximal f l z)
    (hzero : lam = 0 → ballEnergy f z (16 * r) = 0)
    (hlong : ∀ t : ℝ, (l z : ℝ) < t → r ≤ t → ballEnergy f z t ≤
      ENNReal.ofReal ((3 : ℝ) ^ d) * (lam : ℝ≥0∞)) : 0 < lam := by
  by_contra! hn
  have hlam : lam = 0 := le_antisymm hn bot_le
  have hN : truncatedBallMaximal f l z ≤ 0 := by
    refine iSup_le fun t => iSup_le fun hlt => ?_
    by_cases htr : r ≤ t
    · simpa only [hlam, ENNReal.coe_zero, mul_zero] using hlong t hlt htr
    · have ht := (l z).coe_nonneg.trans_lt hlt
      let c := 16 * r / t
      have hc : 0 < c := by dsimp [c]; positivity
      have he : c * t = 16 * r := div_mul_cancel₀ _ ht.ne'
      have hsub : eBall z t ⊆ eBall z (c * t) := by
        rw [he]
        intro y hy
        exact (show vecEuclideanNorm (y - z) < t from hy).trans_le
          (by linarith only [lt_of_not_ge htr, hr])
      have hh := ballEnergy_le_dilate ht hc hsub f
      simpa only [he, hzero hlam, mul_zero] using hh
  exact (not_lt_of_ge hN) (by simpa only [hlam, ENNReal.coe_zero, mul_zero] using hhigh)

/-- The integrated version of e.grad.max (Section 8). The dimension-dependent thresholds precede the scales and
the ball. The harmonic input is p.harmonic at contrast 2 c_eff, with
the actual smooth gradient. The geometric inputs are p.fixed's retained
list (Section 7) and e.grad.geo (Section 8). -/
theorem gradient_moment_core (hd : 3 ≤ d) (Cₕ : ℝ) (hCₕ : 0 ≤ Cₕ) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C ≠ ⊤ ∧
    ∃ cStar ρStar gStar vStar : ℝ, 0 < cStar ∧ 4 ≤ ρStar ∧ 0 < gStar ∧ 0 < vStar ∧
      6 * (cRad d * cAttach d) + 2 ≤ ρStar ∧
      ∀ {D : DimensionalConstants d} {α : ℝ}, 0 ≤ D.rSep → 1 < α →
      ∃ N₀ : ℕ, ∀ (S : ScaleParameters D α), N₀ ≤ S.mBase →
        D.cEff ≤ cStar →
        Summable (fun j : ℕ => S.r j ^ (-((d : ℝ) * D.tau α / 8))) →
        (∑' j : ℕ, S.r j ^ (-((d : ℝ) * D.tau α / 8))) ≤ vStar →
        ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
        ∀ (y : Vec d) (R : ℝ), 0 < R →
        let U := eBall y (2 * R)
        ∀ (K Z : Set (Vec d)) (I : Finset (LBall d))
          (a : Vec d → Mat d) (F : Vec d → Vec d),
          MeasurableSet K → MeasurableSet Z → U \ K ⊆ Z → Z ⊆ U →
          IsNearIdentityOff D.cEff U K a → VecMemLp 2 U F →
          (∀ᵐ y ∂volume.restrict U, y ∈ Z → ∀ ξ,
            (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a y)) ξ)) →
          IsRescaledList H (cRad d * cAttach d) (↑I : Set (LBall d)) →
          (∀ A ∈ I, ∀ B ∈ I, A.label.generation < B.label.generation → A.radius ≤ gStar * B.radius) →
          (∀ A ∈ I, ∀ B ∈ I, A ≠ B → A.label.generation = B.label.generation →
            ρStar * (A.radius + B.radius) ≤ vecEuclideanNorm (A.center - B.center)) →
          (∀ x : Vec d, ∀ s : ℝ, 0 < s → eBall x (4 * s) ⊆ U →
            (∀ A ∈ I, (A.ball ∩ eBall x (2 * s)).Nonempty → A.radius ≤ etaExt d * s) →
            ∀ ω : ℝ, 0 ≤ ω → ω ≤ 1 →
              volume (eBall x (1.6 * s) ∩ ⋃ A ∈ ballsMeeting (eBall x (2 * s)) (↑I : Set (LBall d)),
                  eBall A.center (1.5 * A.radius)) ≤ ENNReal.ofReal ω * volume (eBall x (1.6 * s)) →
              ∀ h : H1Function (eBall x (4 * s)),
                (∀ φ : H10Function (eBall x (4 * s)), ∫ w in eBall x (4 * s),
                  vecDot (matVecMul (a w) (h.grad w)) (φ.grad w) = 0) →
                ∃ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
                  let W := eBall x (1.55 * s)
                  let N := (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator Kᶜ h.grad)).toReal
                  ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
                  (∀ w ∈ W, euclideanCoordLaplacian g w = 0) ∧
                  (∀ w ∈ W, Dg w = fun i => euclideanCoordDeriv i g w) ∧
                  AEStronglyMeasurable Dg (volume.restrict W) ∧
                  (∀ w ∈ eBall x (1.51 * s), vecEuclideanNorm (Dg w) ≤ Cₕ * N) ∧
                  Real.sqrt (integralAverage (eBall x (1.45 * s)) (fun w =>
                    Kᶜ.indicator (fun z => vecNormSq (h.grad z - Dg z)) w +
                    K.indicator (fun z => vecDot (h.grad z)
                      (matVecMul (symmPart (a z)) (h.grad z))) w)) ≤
                    Cₕ * (2 * D.cEff + ω ^ min (1 / 4 : ℝ) (1 / d)) * N) →
          ∀ u : H1Function U,
            (∀ φ : H10Function U, ∫ w in U,
              vecDot (matVecMul (a w) (u.grad w) + F w) (φ.grad w) = 0) →
            let f := vecIndicator Z u.grad
            let l := obstacleCutoff I LBall.center LBall.radius
            let G := sourceSize a F
            ∀ m ∈ ({d, 2 * d} : Set ℕ), MemLp G (2 * (m : ℝ≥0∞)) (volume.restrict U) →
            (∫⁻ w in eBall y ((3 / 2) * R), (truncatedBallMaximal f l w) ^ m) ≤
              C * (volume U * (ballEnergy f y (2 * R)) ^ m +
                ∫⁻ w in U, ENNReal.ofReal (G w ^ (2 * m))) := by
  obtain ⟨Cᵦ, hCᵦ, glocal⟩ := gradient_local_of_harmonic hd Cₕ hCₕ
  obtain ⟨ψ, κ, hψ, hψ₁, hψcost, hκ, hκη, hKlarge⟩ := exists_harmonic_scale_parameters hd hCₕ hCᵦ
  let ν : ℝ := 1 / (100 * d)
  let J := 1 + Real.log (500 * κ) / |Real.log ψ|
  let G := (2 : ℝ) ^ d * (2 * Real.sqrt ((2 : ℝ) ^ d)) * 32000 ^ ν * ψ ^ (-(J + 1) * d / 2)
  have hG : 0 < G := by dsimp [G]; positivity
  have hκ₀ := zero_lt_one.trans_le hκ
  obtain ⟨Astar, ε, γ, hAstar, hA₁, hA₂, hε, hεmin, hbudget, hγ, hγ₁, hforce⟩ :=
    exists_witness_parameters d (Cₕ := Cₕ) hκ₀ hG hCᵦ
  have hε₁ : ε ≤ 1 := hεmin.trans ((min_le_left _ _).trans (by norm_num))
  have hεκ : ε ≤ 1 / κ := hεmin.trans (min_le_right _ _)
  obtain ⟨cStar, ρStar, vStar, hcStar, hρStar, hvStar, hρ, hΦ⟩ :=
    exists_obstacle_thresholds (show 0 < d by omega) hψ hε hCᵦ hKlarge
  let gStar := (1 / 50 : ℝ) ^ 2 * ε ^ 2 / (6400 * κ)
  have hgStar : 0 < gStar := by dsimp [gStar]; positivity
  have hρ₄ : 4 ≤ ρStar := (show 4 ≤ 2 * κ + 2 by linarith only [hκ]).trans ((le_max_left _ _).trans hρ)
  have hρκ : 2 * κ + 1 ≤ ρStar :=
    (show 2 * κ + 1 ≤ 2 * κ + 2 by linarith).trans ((le_max_left _ _).trans hρ)
  have hρε : 1 + 32 / ε ≤ ρStar :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hρ)
  have hρc : 6 * (cRad d * cAttach d) + 2 ≤ ρStar :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hρ)
  let A : ℝ := Astar * ε ^ (-2 * ν)
  let A₀ : ℝ≥0 := Real.toNNReal A
  let γ₀ : ℝ≥0 := Real.toNNReal γ
  have hAgt : (3 : ℝ) ^ d < A := by
    have hν : 0 ≤ ν := by dsimp [ν]; positivity
    have hap := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁
      (show -2 * ν ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by norm_num) hν)
    exact hAstar.trans_le (le_mul_of_one_le_right ((by positivity : (0 : ℝ) ≤ 3 ^ d).trans hAstar.le) hap)
  have hApos : 0 < A := (by positivity : 0 < (3 : ℝ) ^ d).trans hAgt
  have hA₀ : (A₀ : ℝ) = A := Real.coe_toNNReal _ hApos.le
  have hγ₀ : (γ₀ : ℝ) = γ := Real.coe_toNNReal _ hγ.le
  have hA₀' : (3 : ℝ) ^ d < A₀ := by rw [hA₀]; exact hAgt
  have hγ₀' : γ₀ ∈ Ioc 0 1 := by
    exact ⟨(Real.toNNReal_pos.mpr hγ), NNReal.coe_le_coe.mp (hγ₀ ▸ hγ₁)⟩
  obtain ⟨C, hC₁, hCtop, hmoment⟩ := gradient_moment_bound hd A₀ γ₀ hA₀' hγ₀'
  refine ⟨C, hC₁, hCtop, cStar, ρStar, gStar, vStar, hcStar, hρ₄, hgStar, hvStar, hρc, ?_⟩
  intro D α hSep hα
  obtain ⟨N₀, hlocal⟩ := glocal hSep hα
  refine ⟨N₀, ?_⟩
  intro S hS hContrast hsum htail n H hH y R hR
  dsimp only
  intro K Z I a F hK hZ hcover hZU ha hF hσ hI hcross hsame hharm u hu m hm hSource
  let U := eBall y (2 * R)
  let f := vecIndicator Z u.grad
  let l := obstacleCutoff I LBall.center LBall.radius
  have hU := isOpen_eBall y (2 * R)
  have hf := sampled_density_integrable hU.measurableSet hZ hZU u
  have hzero : f =ᵐ[volume.restrict Uᶜ] 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) hU.measurableSet.compl] with w hw
    classical
    exact ite_eq_right (fun h => hw (hZU h))
  have hl := obstacle_cutoff_lipschitz I LBall.center LBall.radius
  have hAcast : (A₀ : ℝ≥0∞) = ENNReal.ofReal A := by
    exact (show ENNReal.ofReal (A₀ : ℝ) = (A₀ : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal).symm.trans (congrArg ENNReal.ofReal hA₀)
  have hγcast : (γ₀ : ℝ≥0∞) = ENNReal.ofReal γ := by
    exact (show ENNReal.ofReal (γ₀ : ℝ) = (γ₀ : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal).symm.trans (congrArg ENNReal.ofReal hγ₀)
  have hAweak : ENNReal.ofReal ((3 : ℝ) ^ d) < (A₀ : ℝ≥0∞) := by
    rw [hAcast]
    exact ENNReal.ofReal_lt_ofReal_iff hApos |>.2 hAgt
  apply hmoment m hm f l (sourceSize a F) hf hl y R hR hSource
  intro σ σ' hσ₁ hσσ' hσ₂ lam hlam
  apply gradient_distribution_of_local f l (sourceSize a F) hf hl hR hzero hσ₁ hσσ' hσ₂
    A₀ lam γ₀ hA₀' hγ₀' hlam
  dsimp only
  intro z hz hhigh hM
  let r := 5 * roundInfDist z {w | truncatedBallMaximal f l w ≤ (lam : ℝ≥0∞)}
  obtain ⟨hr, hlarge, _, hcut, henergy, hallowed⟩ :=
    gradient_local_ball f l hf hl hR hσσ' hzero A₀ lam hAweak hlam hz hhigh
  have hσU : eBall y (σ' * R) ⊆ U := fun w hw =>
    (show vecEuclideanNorm (w - y) < σ' * R from hw).trans_le
      (mul_le_mul_of_nonneg_right hσ₂ hR.le)
  have hV : eBall z (16 * r) ⊆ U := hlarge.trans hσU
  have hzB : z ∈ eBall z r := by
    rw [eBall_eq_roundBall z hr]
    exact center_mem_euclideanBall _ hr
  have hlam' : 0 < lam := local_high_forces_positive hr A₀ lam hhigh
    (fun hh => by simpa only [hh, ENNReal.coe_zero, mul_zero, le_zero_iff] using henergy)
    (hallowed z hzB)
  have hpos : 0 < (lam : ℝ) := NNReal.coe_pos.mpr hlam'
  have hlamcast : (lam : ℝ≥0∞) = ENNReal.ofReal (lam : ℝ) :=
    ENNReal.ofReal_coe_nnreal.symm
  have ⟨hgap, hgap'⟩ := gradient_gap_bounds hε hε₁ hκ hr (show gStar ≤ _ from le_rfl)
  obtain ⟨hΦ₁, hΦ₂⟩ := hΦ D.cEff ρStar vStar hContrast le_rfl hvStar.le le_rfl
  have hΦ₁' : Cᵦ * (D.cEff + (1 / κ) ^ (1 / 4 : ℝ) +
      ρStar⁻¹ ^ (1 / 4 : ℝ) + vStar ^ (1 / (4 * d) : ℝ)) ≤
      (10 * ψ / 3) ^ ((d : ℝ) / 2) := by
    rw [one_div, Real.inv_rpow hκ₀.le, ← Real.rpow_neg hκ₀.le]
    simpa only [neg_div] using hΦ₁
  have hh := hlocal S hS n H hH U K Z a F z r ρStar vStar gStar I hU hK hZ hr hV hρ₄ hvStar.le
    hgStar.le hsum htail ha hcover hF hσ hI hcross hsame
    (fun x hx s hs hsr => hharm x s hs (eBall_subset_of_norm_add_le
      (by have hdist : vecEuclideanNorm (x - z) < r := hx; linarith only [hdist, hsr, hr]) |>.trans hV))
    ψ ε κ Astar γ (lam : ℝ) hψ hψ₁ hε hε₁ hκ hκη hεκ hρκ hρε hAstar hγ.le hγ₁ hpos
    hgap hgap' hψcost hΦ₁' hΦ₂ hA₁ hA₂ hbudget hforce u hu hcut
    (by rwa [← hlamcast]) (by rwa [← hγcast, ← hlamcast])
    (fun x hx t hlt htr => by
      rw [ENNReal.ofReal_mul (by positivity), ← hlamcast]
      exact hallowed x hx t hlt htr)
  have he : {w | (lam : ℝ≥0∞) < truncatedBallMaximal f l w}ᶜ =
      {w | truncatedBallMaximal f l w ≤ (lam : ℝ≥0∞)} := by
    ext w
    change (¬ (lam : ℝ≥0∞) < truncatedBallMaximal f l w) ↔ _
    exact not_lt
  rw [he]
  change volume (eBall z r ∩ {x | (A₀ : ℝ≥0∞) * lam < truncatedBallMaximal f l x}) ≤
    (4 * ENNReal.ofReal ((5 : ℝ) ^ d) * (A₀ : ℝ≥0∞) ^ (2 * d))⁻¹ * volume (eBall z r)
  rw [hAcast, hlamcast, ← ENNReal.ofReal_mul hApos.le]
  have hcoef : ENNReal.ofReal ((4 * (5 : ℝ) ^ d * A ^ (2 * d))⁻¹) =
      (4 * ENNReal.ofReal ((5 : ℝ) ^ d) * (ENNReal.ofReal A) ^ (2 * d))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hApos.le]
  exact hh.trans_eq (by rw [hcoef])

end IsotropicDrift.Foundations.GradientCore

end
