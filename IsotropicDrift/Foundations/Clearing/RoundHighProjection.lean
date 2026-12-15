/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.Round
import IsotropicDrift.Foundations.Clearing.RoundTestDensity
import IsotropicDrift.Foundations.Extension.BoundaryGeometry
import IsotropicDrift.Foundations.Neumann.ScaledGradientProjection
import PDEFoundation.PDE.DirichletGradientConvergence
import PDEFoundation.Measure.BallVolume

/-! # The round-domain energy projection with all conjugate Sobolev tests -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE Neumann

variable {d : ℕ} {U : Set (Vec d)}

private theorem two_energy_norm {G : Vec d → Vec d} (hG : GradMemLpOn U 2 G) :
    ‖hG.toHilbertVectorLp‖ = Real.sqrt (∫ x in U, vecNormSq (G x)) := by
  rw [GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm hG]
  have h := toReal_eLpNorm_two_sq_eq_integral_sq hG.memLp_vecEuclideanNorm
  change ((euclideanFieldELpNormOn U 2 G).toReal ^ 2) =
    ∫ x in U, vecEuclideanNorm (G x) ^ 2 at h
  have he : (fun x => vecEuclideanNorm (G x) ^ 2) = fun x => vecNormSq (G x) := by
    funext x
    exact Real.sq_sqrt (vecNormSq_nonneg _)
  rw [he] at h
  change (euclideanFieldELpNormOn U 2 G).toReal = _
  rw [← h, Real.sqrt_sq ENNReal.toReal_nonneg]

private theorem high_of_round_bounds (hU : IsOpen U) (hUt : volume U < ∞)
    {p : ℝ} (hp : 2 ≤ p) (C : ℝ) (hC : 0 ≤ C)
    (hApprox : ∀ (v : W1pFunction U (ENNReal.ofReal (Real.conjExponent p))) {ε : ℝ≥0∞}, 0 < ε →
      ∃ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
        euclideanFieldELpNormOn U (ENNReal.ofReal (Real.conjExponent p))
          (classicalGradient φ - v.grad) < ε)
    (hSolve : ∀ (Y : Vec d → Vec d) (hY : GradMemLpOn U 2 Y),
      ∃ u : H1Function U, MeanZeroOn U u ∧ IsWeakSolution u 0 Y ∧
        Real.sqrt (∫ x in U, vecNormSq (u.grad x)) ≤ ‖hY.toHilbertVectorLp‖)
    (hProj : ∀ (u : H1Function U) {Y : Vec d → Vec d}, IsWeakSolution u 0 Y →
      ∀ hY : GradMemLpOn U (ENNReal.ofReal p) Y, ∃ hG : GradMemLpOn U (ENNReal.ofReal p) u.grad,
        ‖hG.toHilbertVectorLp‖ ≤ C * ‖hY.toHilbertVectorLp‖)
    {Y : Vec d → Vec d} (hY : GradMemLpOn U (ENNReal.ofReal p) Y) :
    ∃ u : H1Function U, MeanZeroOn U u ∧ GradMemLpOn U (ENNReal.ofReal p) u.grad ∧
      (∀ v : W1pFunction U (ENNReal.ofReal (Real.conjExponent p)),
        (∫ x in U, vecDot (u.grad x) (v.grad x)) = ∫ x in U, vecDot (Y x) (v.grad x)) ∧
      euclideanFieldELpNormOn U (ENNReal.ofReal p) u.grad ≤
        ENNReal.ofReal (if p = 2 then 1 else C) * euclideanFieldELpNormOn U (ENNReal.ofReal p) Y := by
  let _ : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUt.ne
  have hpE : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  have hp₁ : 1 < p := (by norm_num : (1 : ℝ) < 2).trans_le hp
  have hY₂ : GradMemLpOn U 2 Y := fun i => (hY i).mono_exponent hpE
  obtain ⟨u, hu₀, hu, hEnergy⟩ := hSolve Y hY₂
  obtain ⟨hG, hGnorm⟩ := hProj u hu hY
  refine ⟨u, hu₀, hG, neumann_test_of_smooth_gradient_approx hU
    (Real.HolderConjugate.conjExponent hp₁) hApprox hu hG hY, ?_⟩
  let B := if p = 2 then (1 : ℝ) else C
  have hB : 0 ≤ B := by dsimp only [B]; split <;> positivity
  have hn : ‖hG.toHilbertVectorLp‖ ≤ B * ‖hY.toHilbertVectorLp‖ := by
    by_cases he : p = 2
    · subst p
      rw [← two_energy_norm u.gradMemL2] at hEnergy
      simp only [GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm] at hEnergy ⊢
      simpa only [B, ite_eq_left rfl, one_mul, ENNReal.ofReal_ofNat] using hEnergy
    · simpa only [B, ite_eq_right he] using hGnorm
  rw [GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm,
    GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm] at hn
  have he := ENNReal.ofReal_le_ofReal hn
  rwa [ENNReal.ofReal_mul hB, ENNReal.ofReal_toReal hG.memLp_vecEuclideanNorm.eLpNorm_ne_top,
    ENNReal.ofReal_toReal hY.memLp_vecEuclideanNorm.eLpNorm_ne_top] at he

/-- The ball case of Section 8 for (2le p<infty),
including the energy contraction with constant one. -/
theorem exists_round_ball_high_neumann_projection (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ (p = 2 → C = 1) ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      let U := euclideanBall z R
      ∀ Y : Vec d → Vec d, GradMemLpOn U (ENNReal.ofReal p) Y →
        ∃ u : H1Function U, MeanZeroOn U u ∧ GradMemLpOn U (ENNReal.ofReal p) u.grad ∧
          (∀ v : W1pFunction U (ENNReal.ofReal (Real.conjExponent p)),
            (∫ x in U, vecDot (u.grad x) (v.grad x)) = ∫ x in U, vecDot (Y x) (v.grad x)) ∧
          euclideanFieldELpNormOn U (ENNReal.ofReal p) u.grad ≤
            ENNReal.ofReal C * euclideanFieldELpNormOn U (ENNReal.ofReal p) Y := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨C, hC, hProj⟩ := exists_gradient_projection_bound_on_euclideanBall hd hp
    refine ⟨if p = 2 then 1 else C, by split <;> positivity, fun he => ite_eq_left he, ?_⟩
    intro z R hR U Y hY
    have hq₁ := (Real.HolderConjugate.conjExponent ((by norm_num : (1 : ℝ) < 2).trans_le hp)).symm.lt
    apply high_of_round_bounds (isOpen_euclideanBall z R) ((volume_euclideanBall_ne_top z hR.le).lt_top)
      hp C hC (fun v _ hε => exists_ball_smooth_gradient_approx z hR hq₁.le v hε)
      _ (hProj z hR) hY
    intro F hF
    obtain ⟨u, hu₀, hu, h⟩ := exists_weakSolution_on_euclideanBall z hR
      (show MemL2On U (0 : Vec (n + 1) → ℝ) from MemLp.zero) (by simp [MeanZeroOn]) hF
    refine ⟨u, hu₀, hu, ?_⟩
    simpa only [MemLp.toLp_zero, norm_zero, mul_zero, zero_add] using h

/-- The fixed-ratio shell case of Section 8 for (2le p<infty),
including the energy contraction with constant one. -/
theorem exists_round_shell_high_neumann_projection (hd : 2 ≤ d) {Q p : ℝ}
    (hQ : 1 < Q) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ (p = 2 → C = 1) ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      let U := Neumann.roundAnnulus z (R * 1) (R * Q)
      ∀ Y : Vec d → Vec d, GradMemLpOn U (ENNReal.ofReal p) Y →
        ∃ u : H1Function U, MeanZeroOn U u ∧ GradMemLpOn U (ENNReal.ofReal p) u.grad ∧
          (∀ v : W1pFunction U (ENNReal.ofReal (Real.conjExponent p)),
            (∫ x in U, vecDot (u.grad x) (v.grad x)) = ∫ x in U, vecDot (Y x) (v.grad x)) ∧
          euclideanFieldELpNormOn U (ENNReal.ofReal p) u.grad ≤
            ENNReal.ofReal C * euclideanFieldELpNormOn U (ENNReal.ofReal p) Y := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨C, hC, hProj⟩ := exists_gradient_projection_bound_on_scaled_roundAnnulus hd one_pos hQ hp
    obtain ⟨_, _, hEnergy⟩ := exists_weakSolution_on_scaled_roundAnnulus hd one_pos hQ
    refine ⟨if p = 2 then 1 else C, by split <;> positivity, fun he => ite_eq_left he, ?_⟩
    intro z R hR U Y hY
    have hq₁ := (Real.HolderConjugate.conjExponent ((by norm_num : (1 : ℝ) < 2).trans_le hp)).symm.lt
    have hRQ := mul_pos hR (zero_lt_one.trans hQ)
    have hlt : R < R * Q := by simpa only [mul_one] using mul_lt_mul_of_pos_left hQ hR
    have he : U = Extension.roundAnnulus z R (R * Q) := by
      change Neumann.roundAnnulus z (R * 1) (R * Q) = _
      rw [mul_one, Neumann.roundAnnulus_eq_ball_sdiff_closedBall z hR.le hRQ]
      ext x
      simp only [mem_sdiff, euclideanBall, euclideanClosedBall, Extension.roundAnnulus,
        mem_ofPred_eq, not_le]
      exact and_comm
    have hfin : volume U < ∞ :=
      lt_of_le_of_lt (measure_mono (Neumann.roundAnnulus_subset_ball z _ hRQ))
        (volume_euclideanBall_ne_top z hRQ.le).lt_top
    apply high_of_round_bounds (U := U) (Neumann.isOpen_roundAnnulus z _ _)
      hfin hp C hC _ _ (hProj z hR) hY
    · intro v ε hε
      revert v
      rw [he]
      intro v
      obtain ⟨φ, hφ, hc, ha⟩ := Extension.exists_compact_smooth_approx_roundAnnulus z hR
        (by simpa only [mul_one] using hlt) hq₁.le v hε
      refine ⟨φ, hφ, hc, ?_⟩
      change eLpNorm (fun x => vecEuclideanNorm ((classicalGradient φ - v.grad) x))
        (ENNReal.ofReal (Real.conjExponent p)) (volumeOn _) < ε
      exact (le_add_of_nonneg_left bot_le).trans_lt ha
    · intro F hF
      obtain ⟨u, hu₀, hu, h⟩ := hEnergy z R hR
        (show MemL2On U (0 : Vec (n + 1) → ℝ) from MemLp.zero) (by simp [MeanZeroOn]) hF
      refine ⟨u, hu₀, hu, ?_⟩
      simpa only [MemLp.toLp_zero, norm_zero, mul_zero, zero_add] using h

end IsotropicDrift.Foundations.Clearing
