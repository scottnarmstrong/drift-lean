/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Analysis.Inequalities.Trudinger.CenteredMaximal

/-!
# Comparing maximal functions on Euclidean balls

The centered maximal function in Section 8 is pointwise equivalent
to the uncentered maximal function used by the exterior estimates.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open PDE PDE.Trudinger Set MeasureTheory
open scoped ENNReal

/-- An uncentered ball through `x` lies in the ball of twice its radius
centered at `x`, giving the dimensional comparison in Section 8. -/
theorem uncenteredBallMaximal_le_centered {d : ℕ} (f : Vec d → ℝ) (x : Vec d) :
    uncenteredBallMaximal f x ≤ (2 : ℝ≥0∞) ^ d * centeredBallMaximal f x := by
  unfold uncenteredBallMaximal
  refine iSup₂_le fun z r => iSup₂_le fun hr hx => ?_
  have hr' : 0 < 2 * r := mul_pos two_pos hr
  have hsub : euclideanBall z r ⊆ euclideanBall x (2 * r) := by
    apply euclideanBall_subset_of_center_norm_add_le hr hr'
    have hx' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hx
    rw [show z - x = -(x - z) by abel, vecEuclideanNorm_neg]
    linarith only [hx']
  let b := volume (euclideanBall z r)
  let B := volume (euclideanBall x (2 * r))
  have hb₀ : b ≠ 0 := (volume_euclideanBall_pos z hr).ne'
  have hbt : b ≠ ⊤ := volume_euclideanBall_ne_top z hr.le
  have hB₀ : B ≠ 0 := (volume_euclideanBall_pos x hr').ne'
  have hBt : B ≠ ⊤ := volume_euclideanBall_ne_top x hr'.le
  have hvol : B = (2 : ℝ≥0∞) ^ d * b := by
    dsimp only [B, b]
    rw [volume_euclideanBall_eq_unit_mul_of_pos x hr',
      volume_euclideanBall_eq_unit_mul_of_pos z hr, mul_pow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)),
      ENNReal.ofReal_ofNat, ← mul_assoc]
  have hsc : b⁻¹ = (2 : ℝ≥0∞) ^ d * B⁻¹ := by
    calc
      b⁻¹ = B * B⁻¹ * b⁻¹ := by rw [ENNReal.mul_inv_cancel hB₀ hBt, one_mul]
      _ = (2 : ℝ≥0∞) ^ d * B⁻¹ * (b * b⁻¹) := by rw [hvol]; ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hb₀ hbt, mul_one]
  calc
    _ ≤ b⁻¹ * ∫⁻ y in euclideanBall x (2 * r), ENNReal.ofReal |f y| :=
      mul_le_mul_right (lintegral_mono_set hsub) _
    _ ≤ _ := by
      rw [hsc, mul_assoc]
      apply mul_le_mul_right
      unfold centeredBallMaximal
      exact le_iSup₂_of_le (2 * r) hr' le_rfl

end IsotropicDrift.Foundations.ExtensionCore

end
