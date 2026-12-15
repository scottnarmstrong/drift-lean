/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.WeightedNorm
import IsotropicDrift.Foundations.Truncation.CoefficientBounds

/-!
# Matrix bounds in the cutoff tests

The three pointwise bounds before Cauchy–Schwarz in
Section 9.
-/

public section

open PDE Matrix

namespace IsotropicDrift.Foundations.HarnackCore

open Truncation

variable {d : ℕ}

private theorem abs_vecDot_transpose_le (A : Mat d) (v w : Vec d)
    (hA : vecEuclideanNorm (matVecMul A w) ≤ 2 * vecEuclideanNorm w) :
    |vecDot w (matVecMul A.transpose v)| ≤ 2 * vecEuclideanNorm w * vecEuclideanNorm v := by
  have he : vecDot w (matVecMul A.transpose v) = vecDot (matVecMul A w) v := by
    change w ⬝ᵥ (A.transpose *ᵥ v) = (A *ᵥ w) ⬝ᵥ v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [he]
  exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right hA (vecEuclideanNorm_nonneg _))

/-- The diffusion pairing where the cutoff varies, with the coefficient bounds from
Section 9. -/
theorem abs_diffusion_cutoff_le (A : Mat d) (v w : Vec d)
    (hE : w ≠ 0 → (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (symmPart A) v))
    (hA : w ≠ 0 → vecEuclideanNorm (matVecMul A w) ≤ 2 * vecEuclideanNorm w) :
    |vecDot w (matVecMul A.transpose v)| ≤
      4 * (vecEuclideanNorm w * formMagnitude (symmPart A) v) := by
  by_cases h : w = 0
  · subst w
    simp [vecDot, vecEuclideanNorm, vecNormSq]
  have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
    have hs := Real.sqrt_le_sqrt (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
  have hlo := sqrt_mul_vecEuclideanNorm_le_formMagnitude (by norm_num : (0 : ℝ) ≤ 1 / 2)
    v (hE h)
  have hgrad : vecEuclideanNorm v ≤ 2 * formMagnitude (symmPart A) v := by
    have := (mul_le_mul_of_nonneg_right hsq (vecEuclideanNorm_nonneg v)).trans hlo
    linarith only [this]
  calc
    _ ≤ 2 * vecEuclideanNorm w * vecEuclideanNorm v := abs_vecDot_transpose_le A v w (hA h)
    _ ≤ 2 * vecEuclideanNorm w * (2 * formMagnitude (symmPart A) v) :=
      mul_le_mul_of_nonneg_left hgrad (mul_nonneg (by norm_num) (vecEuclideanNorm_nonneg w))
    _ = _ := by ring

/-- The drift pairing where the cutoff varies, in the dual matrix norm of
Section 9. -/
theorem abs_drift_cutoff_le (A : Mat d) (b w : Vec d) (hS : (symmPart A).PosDef)
    (hA : w ≠ 0 → vecEuclideanNorm (matVecMul A w) ≤ 2 * vecEuclideanNorm w) :
    |vecDot b w| ≤ 2 * (vecEuclideanNorm w * fluxMagnitude A b) := by
  by_cases hw : w = 0
  · subst w
    simp [vecDot, vecEuclideanNorm, vecNormSq]
  have hs : Real.sqrt 2 ≤ 2 := by
    have ht := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at ht
  have hform := (formMagnitude_symmPart_le (by norm_num : (0 : ℝ) ≤ 2) w (hA hw)).trans
    (mul_le_mul_of_nonneg_right hs (vecEuclideanNorm_nonneg w))
  calc
    _ ≤ fluxMagnitude A b * formMagnitude (symmPart A) w :=
      abs_vecDot_le_formMagnitude hS b w
    _ ≤ fluxMagnitude A b * (2 * vecEuclideanNorm w) :=
      mul_le_mul_of_nonneg_left hform (Real.sqrt_nonneg _)
    _ = _ := by ring

end IsotropicDrift.Foundations.HarnackCore

end
