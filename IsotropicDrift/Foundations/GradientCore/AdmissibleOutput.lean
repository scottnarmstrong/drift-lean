/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.GradientOutput
public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.GradientCore.Cutoff
import IsotropicDrift.Foundations.GradientCore.LocalDirichlet

/-! # Recovering the gradient off the outer obstacle -/

public section

open PDE MeasureTheory Set
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

/-- The buffer in p.fixed(c) (Section 7) implies the zero-cutoff statement
in Section 8. -/
theorem cutoff_zero_of_outer_dilates (I : Finset (LBall d)) {K : Set (Vec d)}
    (hbuffer : ∀ A ∈ I, eBall A.center (1.02 * A.radius) ⊆ K)
    {x : Vec d} (hx : x ∉ K) : obstacleCutoff I LBall.center LBall.radius x = 0 := by
  apply obstacle_cutoff_eq_zero
  intro A hA
  by_contra! h
  have hdist₀ : 0 ≤ roundInfDist x A.ball := Metric.infDist_nonneg
  change roundInfDist x A.ball < (1 / 50 : ℝ) * A.radius at h
  have ha : 0 < A.radius := by linarith only [hdist₀, h]
  have hne : (Internal.toHilbert '' A.ball).Nonempty := by
    refine ⟨Internal.toHilbert A.center, mem_image_of_mem _ ?_⟩
    rw [show A.ball = eBall A.center A.radius from rfl, eBall_eq_roundBall A.center ha]
    exact center_mem_euclideanBall _ ha
  obtain ⟨w, hw, hdist⟩ := (Metric.infDist_lt_iff hne).mp h
  obtain ⟨v, hv, rfl⟩ := hw
  rw [dist_toHilbert_eq] at hdist
  have hdist' : vecEuclideanNorm (v - A.center) < A.radius := hv
  have htri := norm_sub_triangle x v A.center
  exact hx (hbuffer A hA (by
    change vecEuclideanNorm (x - A.center) < 1.02 * A.radius
    linarith only [hdist, hdist', htri]))

/-- The output step of Section 8, used in part (i).
The input is the integrated maximal moment on B_(1.5R), with the measure
of B on the energy term as in Section 8. -/
theorem admissible_pair_output (hd : 3 ≤ d) {m : ℕ} (hm : 0 < m)
    (y : Vec d) {R : ℝ} (hR : 0 < R) {K₁ K₂ : Set (Vec d)}
    (hK₁ : MeasurableSet K₁) (hK₂ : MeasurableSet K₂) (hK : K₁ ⊆ K₂)
    (I : Finset (LBall d)) (hbuffer : ∀ A ∈ I, eBall A.center (1.02 * A.radius) ⊆ K₂)
    (u : H1Function (eBall y (2 * R))) (H : Vec d → ℝ)
    (hH : MemLp H (2 * (m : ℝ≥0∞)) (volume.restrict (eBall y (2 * R))))
    (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    let P := eBall y (2 * R)
    let f := vecIndicator (P \ K₁) u.grad
    let l := obstacleCutoff I LBall.center LBall.radius
    (∫⁻ x in eBall y (1.5 * R), (truncatedBallMaximal f l x) ^ m) ≤
      C * (volume (eBall y R) * ballEnergy f y (2 * R) ^ m +
        ∫⁻ x in P, ENNReal.ofReal (H x ^ (2 * m))) →
    VecMemLp (2 * (m : ℝ≥0∞)) (eBall y R) (vecIndicator K₂ᶜ u.grad) ∧
    vecAvgLpNorm (2 * (m : ℝ≥0∞)) (eBall y R) (vecIndicator K₂ᶜ u.grad) ≤
      max 1 (ENNReal.ofReal ((2 : ℝ) ^ d) * C) *
        (vecAvgLpNorm 2 P (vecIndicator K₁ᶜ u.grad) +
          avgLpNorm (2 * (m : ℝ≥0∞)) P H) := by
  dsimp only
  intro hN
  let P := eBall y (2 * R)
  let B := eBall y R
  let f := vecIndicator (P \ K₁) u.grad
  let p := vecIndicator K₁ᶜ u.grad
  let g := vecIndicator K₂ᶜ u.grad
  let l := obstacleCutoff I LBall.center LBall.radius
  have hBP : B ⊆ P := fun x hx => (show vecEuclideanNorm (x - y) < R from hx).trans_le
    (by linarith only [hR])
  have hP := (isOpen_eBall y (2 * R)).measurableSet
  have hB := (isOpen_eBall y R).measurableSet
  have hF := vecIndicator_memVectorL2 (hP.diff hK₁) u.gradMemL2
  have hG : MemVectorL2On B g :=
    vecIndicator_memVectorL2 hK₂.compl
      (fun i => (u.gradMemL2 i).mono_measure (Measure.restrict_mono hBP le_rfl))
  have hfP : IntegrableOn (fun x => vecNormSq (f x)) P := by
    simpa only [vecEuclideanNorm_sq, IntegrableOn, volumeOn] using hF.memLp_vecEuclideanNorm.integrable_sq
  have hzero (x : Vec d) (hx : x ∉ P) : f x = 0 :=
    ite_eq_right (fun ha => hx ha.1)
  have hf : Integrable (fun x => vecNormSq (f x)) volume := by
    apply (hfP.integrable_indicator hP).congr
    apply ae_of_all
    intro x
    by_cases hx : x ∈ P
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      change 0 = vecNormSq (f x)
      rw [hzero x hx]
      simp [vecNormSq_eq_sum_sq]
  have hsample := sampled_gradient_moment_le hd f l K₂ᶜ y R m hR hK₂.compl hf
    (fun x hx => cutoff_zero_of_outer_dilates I hbuffer hx.1)
  have hfg (x : Vec d) (hx : x ∈ B) :
      ENNReal.ofReal (vecNormSq (g x)) ^ m =
      K₂ᶜ.indicator (fun w => ENNReal.ofReal (vecNormSq (f w)) ^ m) x := by
    classical
    by_cases hKx : x ∈ K₂ᶜ
    · have hx₁ : x ∉ K₁ := fun hx₁ => hKx (hK hx₁)
      simp only [g, f, vecIndicator, ite_eq_left hKx, ite_eq_left (show x ∈ P \ K₁ from ⟨hBP hx, hx₁⟩),
        indicator_of_mem hKx]
    · rw [indicator_of_notMem hKx]
      dsimp only [g]
      rw [vecIndicator, ite_eq_right hKx, show vecNormSq (0 : Vec d) = 0 by simp [vecNormSq_eq_sum_sq],
        ENNReal.ofReal_zero, zero_pow hm.ne']
  have hfp (x : Vec d) (hx : x ∈ P) : f x = p x := by
    classical
    by_cases hKx : x ∈ K₁ᶜ
    · simp only [f, p, vecIndicator, ite_eq_left hKx, ite_eq_left (show x ∈ P \ K₁ from ⟨hx, hKx⟩)]
    · simp only [f, p, vecIndicator, ite_eq_right hKx,
        ite_eq_right (show x ∉ P \ K₁ from fun h => hKx h.2)]
  have hE : ballEnergy f y (2 * R) = ballEnergy p y (2 * R) := by
    unfold ballEnergy
    congr 1
    apply setLIntegral_congr_fun hP
    intro x hx
    change ENNReal.ofReal (vecNormSq (f x)) = _
    rw [hfp x hx]
  have hmass : (∫⁻ x in B, ENNReal.ofReal (vecNormSq (g x)) ^ m) ≤
      C * (volume P * ballEnergy p y (2 * R) ^ m + ∫⁻ x in P, ENNReal.ofReal (H x ^ (2 * m))) := by
    calc
      _ = ∫⁻ x in B, K₂ᶜ.indicator (fun w => ENNReal.ofReal (vecNormSq (f w)) ^ m) x :=
        setLIntegral_congr_fun hB hfg
      _ = ∫⁻ x in K₂ᶜ ∩ B, ENNReal.ofReal (vecNormSq (f x)) ^ m := by
        rw [lintegral_indicator hK₂.compl, Measure.restrict_restrict hK₂.compl]
      _ ≤ _ := by
        rw [show (1.5 : ℝ) = 3 / 2 by norm_num, hE] at hN
        exact hsample.trans (hN.trans (mul_le_mul_right
          (add_le_add_left (mul_le_mul_left (measure_mono hBP) _) _) _))
  exact normalized_gradient_norm_of_moment hm y hR C hC g p H
    (aemeasurable_pi_iff.2 fun i => (hG i).aemeasurable).aestronglyMeasurable
    (vecIndicator_memVectorL2 hK₁.compl u.gradMemL2) hH hmass

end IsotropicDrift.Foundations.GradientCore

end
