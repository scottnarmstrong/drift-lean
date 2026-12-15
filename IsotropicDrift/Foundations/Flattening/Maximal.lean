/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Analysis.Inequalities.Trudinger.CenteredMaximal

/-!
# Centered maximal estimates for sampling balls

Comparison of the literal centered Euclidean-ball maximal function with
the uncentered function used in the strong maximal inequality.
-/

public section

open MeasureTheory Set PDE PDE.Trudinger
open scoped ENNReal

namespace IsotropicDrift.Foundations.Flattening

private theorem ball_subset_double {d : ℕ} {x z : Vec d} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ euclideanBall z r) : euclideanBall z r ⊆ euclideanBall x (2 * r) := by
  intro y hy
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr] at hx hy
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos two_pos hr)]
  have he : y - x = (y - z) + -(x - z) := by abel
  rw [he]
  refine (vecEuclideanNorm_add_le _ _).trans_lt ?_
  rw [vecEuclideanNorm_neg, two_mul]
  exact add_lt_add hy hx

/-- Taking the supremum over balls containing the point costs at most
the volume ratio between a ball and a centered ball of twice its radius. -/
theorem uncenteredBallMaximal_le_centered {d : ℕ} (g : Vec d → ℝ) (x : Vec d) :
    uncenteredBallMaximal g x ≤ (2 : ℝ≥0∞) ^ d * centeredBallMaximal g x := by
  unfold uncenteredBallMaximal
  refine iSup_le fun z => iSup_le fun r => iSup_le fun hr => iSup_le fun hx => ?_
  let V := volume (euclideanBall z r)
  let W := volume (euclideanBall x (2 * r))
  have hW : W = (2 : ℝ≥0∞) ^ d * V := by
    dsimp only [V, W]
    rw [volume_euclideanBall_eq_unit_mul_of_pos _ (mul_pos two_pos hr),
      volume_euclideanBall_eq_unit_mul_of_pos _ hr, mul_pow,
      ENNReal.ofReal_mul (pow_nonneg two_pos.le _)]
    norm_num
    ac_rfl
  have hcancel : (2 : ℝ≥0∞) ^ d * W⁻¹ = V⁻¹ := by
    rw [hW, ENNReal.mul_inv (by simp) (by simp [V])]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
  calc
    _ ≤ V⁻¹ * ∫⁻ y in euclideanBall x (2 * r), ENNReal.ofReal |g y| :=
      mul_le_mul_right (lintegral_mono_set (ball_subset_double hr hx)) _
    _ = (2 : ℝ≥0∞) ^ d * (W⁻¹ * ∫⁻ y in euclideanBall x (2 * r), ENNReal.ofReal |g y|) := by
      rw [← mul_assoc, hcancel]
    _ ≤ _ := by
      apply mul_le_mul_right
      unfold centeredBallMaximal
      exact le_iSup₂_of_le (2 * r) (mul_pos two_pos hr) le_rfl

/-- Pointwise domination for input magnitudes also passes to centered maxima. -/
theorem centeredBallMaximal_mono_ae {d : ℕ} {f g : Vec d → ℝ}
    (h : ∀ᵐ x ∂volume, |f x| ≤ |g x|) (x : Vec d) :
    centeredBallMaximal f x ≤ centeredBallMaximal g x := by
  refine iSup₂_le fun r hr => ?_
  refine le_iSup₂_of_le r hr (mul_le_mul_right (lintegral_mono_ae ?_) _)
  exact (ae_restrict_of_ae h).mono fun _ hy => ENNReal.ofReal_le_ofReal hy

end IsotropicDrift.Foundations.Flattening
