/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Potentials.Shells
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Local and tail norms of power kernels

These bounds supply the kernel estimates, including the
order-one kernel in (E.3) and the Newton term near (A.3).
-/

public section

namespace IsotropicDrift.Foundations.Potentials

open MeasureTheory Set PDE
open scoped ENNReal

variable {d : ℕ}

/-- The integral of one on a round ball, expressed as its dimensional factor times a power. -/
theorem lintegral_one_euclideanBall (x : Vec d) {R : ℝ} (hR : 0 < R) :
    ∫⁻ _ in euclideanBall x R, (1 : ℝ≥0∞) =
      volume (euclideanBall (0 : Vec d) 1) * ENNReal.ofReal (R ^ (d : ℝ)) := by
  rw [lintegral_const, one_mul, Measure.restrict_apply_univ,
    volume_euclideanBall_eq_unit_mul_of_pos x hR, Real.rpow_natCast, mul_comm]

private theorem eLpNorm_radial_eq (x : Vec d) (S : Set (Vec d)) (s : ℝ) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun y => vecEuclideanNorm (x - y) ^ s) (ENNReal.ofReal p) (volume.restrict S) =
      (∫⁻ y in S, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (s * p))) ^ (1 / p) := by
  have hm : Measurable (fun y : Vec d => vecEuclideanNorm (x - y) ^ s) :=
    (measurable_vecEuclideanNorm.comp (measurable_const.sub measurable_id)).pow_const _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  congr 1
  apply lintegral_congr
  intro y
  have hy : 0 ≤ vecEuclideanNorm (x - y) := vecEuclideanNorm_nonneg _
  rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hy s),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hy s) hp.le, ← Real.rpow_mul hy]

private theorem root_kernel_bound {p R u : ℝ} (hp : 0 < p) (hR : 0 ≤ R) {A : ℝ≥0∞}
    (hA : A ≠ ⊤) {I : ℝ≥0∞} (hI : I ≤ A * ENNReal.ofReal (R ^ u)) :
    I ^ (1 / p) ≤ ENNReal.ofReal ((A.toReal ^ (1 / p)) * R ^ (u / p)) := by
  apply (ENNReal.rpow_le_rpow hI (by positivity)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  nth_rw 1 [← ENNReal.ofReal_toReal hA]
  rw [
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR _) (by positivity),
    ← Real.rpow_mul hR, ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← div_eq_mul_one_div u p]

/-- Interior norm of a negative power kernel whenever its p-th power is locally integrable. -/
theorem exists_eLpNorm_ball_radial_le (d : ℕ) {s p : ℝ} (hs : s < 0) (hp : 0 < p)
    (hsp : 0 < s * p + d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (R : ℝ), 0 < R →
      eLpNorm (fun y => vecEuclideanNorm (x - y) ^ s) (ENNReal.ofReal p)
        (volume.restrict (euclideanBall x R)) ≤ ENNReal.ofReal (C * R ^ ((s * p + d) / p)) := by
  let A := volume (euclideanBall (0 : Vec d) 1) *
    ENNReal.ofReal (((1 / 2 : ℝ) ^ (s * p)) / (1 - (1 / 2 : ℝ) ^ (s * p + d)))
  have hden : 0 < 1 - (1 / 2 : ℝ) ^ (s * p + d) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hsp)
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top (volume_euclideanBall_ne_top _ zero_le_one) ENNReal.ofReal_ne_top
  have hA0 : A ≠ 0 := mul_ne_zero (volume_euclideanBall_pos _ one_pos).ne'
    (ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hden)).ne'
  refine ⟨A.toReal ^ (1 / p), Real.rpow_pos_of_pos (ENNReal.toReal_pos hA0 hA) _, ?_⟩
  intro x R hR
  rw [eLpNorm_radial_eq x _ s hp]
  apply root_kernel_bound hp hR.le hA
  simpa only [mul_one] using lintegral_ball_rpow_mul_le x hR (mul_neg_of_neg_of_pos hs hp) hsp
    (w := fun _ => 1) aemeasurable_const (volume (euclideanBall (0 : Vec d) 1))
    (fun _ hr => (lintegral_one_euclideanBall x hr).le)

/-- Exterior norm of a negative power kernel whenever its p-th power decays integrably at infinity. -/
theorem exists_eLpNorm_compl_ball_radial_le (d : ℕ) {s p : ℝ} (hs : s ≤ 0) (hp : 0 < p)
    (hsp : s * p + d < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (R : ℝ), 0 < R →
      eLpNorm (fun y => vecEuclideanNorm (x - y) ^ s) (ENNReal.ofReal p)
        (volume.restrict (euclideanBall x R)ᶜ) ≤ ENNReal.ofReal (C * R ^ ((s * p + d) / p)) := by
  let A := volume (euclideanBall (0 : Vec d) 1) *
    ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ) / (1 - (2 : ℝ) ^ (s * p + d)))
  have hden : 0 < 1 - (2 : ℝ) ^ (s * p + d) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hsp)
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top (volume_euclideanBall_ne_top _ zero_le_one) ENNReal.ofReal_ne_top
  have hA0 : A ≠ 0 := mul_ne_zero (volume_euclideanBall_pos _ one_pos).ne'
    (ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hden)).ne'
  refine ⟨A.toReal ^ (1 / p), Real.rpow_pos_of_pos (ENNReal.toReal_pos hA0 hA) _, ?_⟩
  intro x R hR
  rw [eLpNorm_radial_eq x _ s hp]
  apply root_kernel_bound hp hR.le hA
  simpa only [mul_one] using lintegral_compl_ball_rpow_mul_le x hR (mul_nonpos_of_nonpos_of_nonneg hs hp.le)
    hsp (w := fun _ => 1) aemeasurable_const (volume (euclideanBall (0 : Vec d) 1))
    (fun _ hr => (lintegral_one_euclideanBall x hr).le)

/-- The order-one kernel has L^{(2d)'} norm bounded by a dimensional constant times the square
root of the radius of the ball about its pole. -/
theorem exists_eLpNorm_ball_rieszKernelOne_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (R : ℝ), 0 < R →
      eLpNorm (fun y => rieszKernelOne d (x - y)) (ENNReal.ofReal (2 * d / (2 * d - 1)))
        (volume.restrict (euclideanBall x R)) ≤ ENNReal.ofReal (C * R ^ (1 / 2 : ℝ)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let p : ℝ := 2 * d / (2 * d - 1)
  have hp : 0 < p := div_pos (by positivity) (by linarith)
  have heq : (1 - (d : ℝ)) * p + d = p / 2 := by
    have hmul : p * (2 * (d : ℝ) - 1) = 2 * d :=
      div_mul_cancel₀ _ (by linarith)
    nlinarith only [hmul]
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_ball_radial_le d (show 1 - (d : ℝ) < 0 by linarith) hp
    (by rw [heq]; positivity)
  refine ⟨C, hC, fun x R hR => ?_⟩
  have he : (p / 2) / p = 1 / 2 := by field_simp
  simpa only [rieszKernelOne, heq, he] using h x R hR

/-- The compactly truncated order-one kernel is an admissible Young kernel with the
scale exponent dictated by its integrability power. -/
theorem exists_memLp_truncated_rieszKernelOne (d : ℕ) (hd : 2 ≤ d) {p : ℝ}
    (hp : 0 < p) (hpd : (d - 1 : ℝ) * p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R →
      MemLp ((euclideanBall (0 : Vec d) R).indicator (rieszKernelOne d))
        (ENNReal.ofReal p) volume ∧
      eLpNorm ((euclideanBall (0 : Vec d) R).indicator (rieszKernelOne d))
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C * R ^ (1 - d + d / p)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, hC, hb⟩ := exists_eLpNorm_ball_radial_le d (show 1 - (d : ℝ) < 0 by linarith)
    hp (show 0 < (1 - (d : ℝ)) * p + d by linarith)
  refine ⟨C, hC, fun R hR => ?_⟩
  have he : ((1 - (d : ℝ)) * p + d) / p = 1 - d + d / p := by
    rw [add_div, mul_div_cancel_right₀ _ hp.ne']
  have h : eLpNorm (rieszKernelOne d) (ENNReal.ofReal p)
      (volume.restrict (euclideanBall (0 : Vec d) R)) ≤ ENNReal.ofReal (C * R ^ (1 - d + d / p)) := by
    change eLpNorm (fun y : Vec d => vecEuclideanNorm y ^ (1 - (d : ℝ))) (ENNReal.ofReal p)
      (volume.restrict (euclideanBall (0 : Vec d) R)) ≤ _
    simpa only [he, zero_sub, vecEuclideanNorm_neg] using hb 0 R hR
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (isOpen_euclideanBall (0 : Vec d) R).measurableSet] at h
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top, h⟩

/-- The order-two Newton kernel has L^{(2d)'} norm bounded by a dimensional constant
times radius to the power three halves, as in (P.19). -/
theorem exists_eLpNorm_ball_newtonKernel_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (R : ℝ), 0 < R →
      eLpNorm (fun y => vecEuclideanNorm (x - y) ^ (2 - (d : ℝ)))
        (ENNReal.ofReal (2 * d / (2 * d - 1))) (volume.restrict (euclideanBall x R)) ≤
          ENNReal.ofReal (C * R ^ (3 / 2 : ℝ)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let p : ℝ := 2 * d / (2 * d - 1)
  have hp : 0 < p := div_pos (by positivity) (by linarith)
  have heq : (2 - (d : ℝ)) * p + d = 3 * p / 2 := by
    have hmul : p * (2 * (d : ℝ) - 1) = 2 * d :=
      div_mul_cancel₀ _ (by linarith)
    nlinarith only [hmul]
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_ball_radial_le d (show 2 - (d : ℝ) < 0 by linarith) hp
    (by rw [heq]; positivity)
  refine ⟨C, hC, fun x R hR => ?_⟩
  have he : (3 * p / 2) / p = 3 / 2 := by field_simp
  simpa only [heq, he] using h x R hR

end IsotropicDrift.Foundations.Potentials
