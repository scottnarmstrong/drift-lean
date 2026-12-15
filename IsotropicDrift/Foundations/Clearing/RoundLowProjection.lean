/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.Round
import IsotropicDrift.Foundations.Clearing.LowProjectionExtension
import IsotropicDrift.Foundations.Clearing.RoundProjectionDual
import IsotropicDrift.Foundations.Neumann.ScaledGradientProjection
import IsotropicDrift.Foundations.PoincareForms.Shells
import IsotropicDrift.Foundations.PoincareForms.Wirtinger
import PDEFoundation.PDE.DirichletGradientConvergence
import PDEFoundation.Measure.BallVolume

/-! # The round Neumann projection below the energy exponent -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE Neumann

variable {d : ℕ} {U : Set (Vec d)}

private theorem conjExponent_ge_two {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) :
    2 ≤ Real.conjExponent p := by
  rw [Real.conjExponent, le_div_iff₀ (by linarith only [hp])]
  linarith only [hp₂]

private theorem toReal_norm_bound {p : ℝ} {L : ℝ} (hL : 0 ≤ L)
    {v : W1pFunction U (ENNReal.ofReal p)}
    (h : eLpNormOn U (ENNReal.ofReal p) v ≤
      ENNReal.ofReal L * euclideanFieldELpNormOn U (ENNReal.ofReal p) v.grad) :
    (eLpNormOn U (ENNReal.ofReal p) v).toReal ≤
      L * (euclideanFieldELpNormOn U (ENNReal.ofReal p) v.grad).toReal := by
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    v.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_ne_top) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] at he

private theorem unnormalize {p : ℝ≥0∞} {v w : Vec d → ℝ} {L : ℝ≥0∞}
    (hU₀ : 0 < volume U) (hUt : volume U < ∞)
    (h : avgLpNorm p U v ≤ L * avgLpNorm p U w) :
    eLpNormOn U p v ≤ L * eLpNormOn U p w := by
  let k := (volume U)⁻¹ ^ (1 / p).toReal
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm p hUt.ne,
    PoincareForms.avgLpNorm_eq_mul_eLpNorm p hUt.ne, mul_left_comm L] at h
  have h₀ : k ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr hUt.ne))
    (ENNReal.inv_ne_top.mpr hU₀.ne')).ne'
  have ht : k ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero (ENNReal.inv_ne_zero.mpr hUt.ne)
    (ENNReal.inv_ne_top.mpr hU₀.ne')
  exact (ENNReal.mul_le_mul_iff_left h₀ ht).mp
    ((mul_comm _ k).le.trans (h.trans (mul_comm k _).le))

private theorem low_of_round_bounds (hU₀ : 0 < volume U) (hUt : volume U < ∞)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) (L C : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hP : ∀ v : W1pFunction U (ENNReal.ofReal p), MeanZeroOn U v →
      (eLpNormOn U (ENNReal.ofReal p) v).toReal ≤
        L * (euclideanFieldELpNormOn U (ENNReal.ofReal p) v.grad).toReal)
    (hSolve : ∀ F : Vec d → Vec d, GradMemLpOn U 2 F →
      ∃ u : H1Function U, MeanZeroOn U u ∧ IsWeakSolution u 0 F)
    (hProj : ∀ (u : H1Function U) {Z : Vec d → Vec d}, IsWeakSolution u 0 Z →
      ∀ hZ : GradMemLpOn U (ENNReal.ofReal (Real.conjExponent p)) Z,
      ∃ hG : GradMemLpOn U (ENNReal.ofReal (Real.conjExponent p)) u.grad,
        ‖hG.toHilbertVectorLp‖ ≤ C * ‖hZ.toHilbertVectorLp‖)
    {Y : Vec d → Vec d} (hY : GradMemLpOn U (ENNReal.ofReal p) Y) :
    ∃ w : W1pFunction U (ENNReal.ofReal p), MeanZeroOn U w ∧
      (∀ v : W1pFunction U (ENNReal.ofReal (Real.conjExponent p)),
        (∫ x in U, vecDot (w.grad x) (v.grad x)) = ∫ x in U, vecDot (Y x) (v.grad x)) ∧
      euclideanFieldELpNormOn U (ENNReal.ofReal p) w.grad ≤
        ENNReal.ofReal (d * C) * euclideanFieldELpNormOn U (ENNReal.ofReal p) Y := by
  let _ : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUt.ne
  have hq : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.conjExponent p) := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (conjExponent_ge_two hp hp₂)
  apply exists_low_neumann_projection hU₀ hUt hp hp₂ L (d * C) hL (by positivity) hP hSolve _ hY
  intro F u hu
  have h := (neumann_gradient_bound_of_conjugate hUt hp hp₂ C hC (by
    intro Z hZ
    obtain ⟨v, _, hv⟩ := hSolve Z (fun i => (hZ i).mono_exponent hq)
    obtain ⟨hG, h⟩ := hProj v hv hZ
    refine ⟨v, hv, hG, ?_⟩
    rw [GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm,
      GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm] at h
    have he := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hG.memLp_vecEuclideanNorm.eLpNorm_ne_top,
      ENNReal.ofReal_toReal hZ.memLp_vecEuclideanNorm.eLpNorm_ne_top] at he) hu).2
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast] using h

/-- The ball case of the Neumann projection for (1 < p le 2)
(Section 8), uniformly in center and radius. -/
theorem exists_round_ball_low_neumann_projection (hd : 2 ≤ d) {p : ℝ}
    (hp : 1 < p) (hp₂ : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      let U := euclideanBall z R
      ∀ Y : Vec d → Vec d, GradMemLpOn U (ENNReal.ofReal p) Y →
        ∃ w : W1pFunction U (ENNReal.ofReal p), MeanZeroOn U w ∧
          (∀ v : W1pFunction U (ENNReal.ofReal (Real.conjExponent p)),
            (∫ x in U, vecDot (w.grad x) (v.grad x)) = ∫ x in U, vecDot (Y x) (v.grad x)) ∧
          euclideanFieldELpNormOn U (ENNReal.ofReal p) w.grad ≤
            ENNReal.ofReal C * euclideanFieldELpNormOn U (ENNReal.ofReal p) Y := by
  obtain ⟨C, hC, hProj⟩ := exists_gradient_projection_bound_on_euclideanBall hd
    (conjExponent_ge_two hp hp₂)
  refine ⟨d * C, by positivity, ?_⟩
  intro z R hR U Y hY
  have hfin := (volume_euclideanBall_ne_top z hR.le).lt_top
  apply low_of_round_bounds (volume_euclideanBall_pos z hR) hfin hp hp₂
    ((2 : ℝ)^d * (2 * R)) C (by positivity) hC _ _ (hProj z hR) hY
  · intro v hv
    apply toReal_norm_bound (by positivity)
    have h := PoincareForms.poincareWirtinger_ball hp.le z hR v
    change eLpNorm v.toFun (ENNReal.ofReal p) (volume.restrict U) ≤
      ENNReal.ofReal ((2 : ℝ)^d * (2 * R)) *
        eLpNorm (fun x => vecEuclideanNorm (v.grad x)) (ENNReal.ofReal p) (volume.restrict U)
    simpa only [integralAverage_eq_zero_of_meanZeroOn hv, sub_zero] using h
  · intro F hF
    obtain ⟨u, hu₀, hu, _⟩ := exists_weakSolution_on_euclideanBall z hR
      (show MemL2On U (0 : Vec d → ℝ) from MemLp.zero) (by simp [MeanZeroOn]) hF
    exact ⟨u, hu₀, hu⟩

/-- The fixed-ratio shell case of the Neumann projection for (1 < p le 2)
(Section 8), uniformly in center and radius. -/
theorem exists_round_shell_low_neumann_projection (hd : 2 ≤ d) {Q p : ℝ}
    (hQ : 1 < Q) (hp : 1 < p) (hp₂ : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      let U := Neumann.roundAnnulus z (R * 1) (R * Q)
      ∀ Y : Vec d → Vec d, GradMemLpOn U (ENNReal.ofReal p) Y →
        ∃ w : W1pFunction U (ENNReal.ofReal p), MeanZeroOn U w ∧
          (∀ v : W1pFunction U (ENNReal.ofReal (Real.conjExponent p)),
            (∫ x in U, vecDot (w.grad x) (v.grad x)) = ∫ x in U, vecDot (Y x) (v.grad x)) ∧
          euclideanFieldELpNormOn U (ENNReal.ofReal p) w.grad ≤
            ENNReal.ofReal C * euclideanFieldELpNormOn U (ENNReal.ofReal p) Y := by
  obtain ⟨C, hC, hProj⟩ := exists_gradient_projection_bound_on_scaled_roundAnnulus hd one_pos hQ
    (conjExponent_ge_two hp hp₂)
  obtain ⟨_, _, hEnergy⟩ := exists_weakSolution_on_scaled_roundAnnulus hd one_pos hQ
  obtain ⟨L, hL, hP⟩ := PoincareForms.exists_poincare_shell hd hQ hp
  refine ⟨d * C, by positivity, ?_⟩
  intro z R hR U Y hY
  have hRQ : 0 < R * Q := mul_pos hR (zero_lt_one.trans hQ)
  have he : U = IsotropicDrift.Foundations.roundAnnulus z R (Q * R) := by
    change Neumann.roundAnnulus z (R * 1) (R * Q) = _
    rw [mul_one, Neumann.roundAnnulus_eq_ball_sdiff_closedBall z hR.le hRQ, mul_comm R Q]
    rfl
  have hpos : 0 < volume U := by
    rw [he]
    exact IsotropicDrift.Foundations.volume_roundAnnulus_pos (by omega) z hR.le
      (lt_mul_of_one_lt_left hR hQ)
  have hfin : volume U < ∞ := by
    rw [he]
    exact IsotropicDrift.Foundations.volume_roundAnnulus_lt_top z _ (by positivity)
  apply low_of_round_bounds hpos hfin hp hp₂ (L * R) C (by positivity) hC _ _ (hProj z hR) hY
  · intro v hv
    apply toReal_norm_bound (by positivity)
    apply unnormalize hpos hfin
    have hh := hP z R hR
    rw [← he] at hh
    simpa only [integralAverage_eq_zero_of_meanZeroOn hv, sub_zero] using hh v
  · intro F hF
    obtain ⟨u, hu₀, hu, _⟩ := hEnergy z R hR
      (show MemL2On U (0 : Vec d → ℝ) from MemLp.zero) (by simp [MeanZeroOn]) hF
    exact ⟨u, hu₀, hu⟩

end IsotropicDrift.Foundations.Clearing
