/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.CrescentGeometry

/-! # Euclidean chart bounds

Section 4 of an earlier version, proof step `ss.current.lift#shell-chart`.
The ambient continuous linear maps use the coordinate supremum norm.
Convert Euclidean bounds only at the boundary with the infrastructure.
-/

public section

open PDE

namespace IsotropicDrift.Foundations.Clearing

/-- Convert a Euclidean operator bound to a dimension-dependent bound in
the ambient continuous linear map norm. -/
theorem opNorm_le_of_vecEuclideanNorm_bound {d : ℕ} {L : Vec d →L[ℝ] Vec d}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, vecEuclideanNorm (L x) ≤ C * vecEuclideanNorm x) :
    ‖L‖ ≤ C * max 1 (Real.sqrt d) := by
  apply ContinuousLinearMap.opNorm_le_bound L (mul_nonneg hC ((zero_le_one' ℝ).trans (le_max_left _ _)))
  intro x
  calc
    ‖L x‖ ≤ vecEuclideanNorm (L x) := norm_le_vecEuclideanNorm _
    _ ≤ C * vecEuclideanNorm x := h x
    _ ≤ C * (Real.sqrt d * ‖x‖) :=
      mul_le_mul_of_nonneg_left (vecEuclideanNorm_le_sqrt_natCast_mul_norm _) hC
    _ ≤ (C * max 1 (Real.sqrt d)) * ‖x‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)) hC

/-- Convert the Euclidean curvature bound to the same bound used by the
coordinate chart infrastructure. -/
theorem norm_le_three_mul_max_of_vecEuclideanNorm_le {d : ℕ} {β : Vec d}
    (hβ : vecEuclideanNorm β ≤ 3) : ‖β‖ ≤ 3 * max 1 (Real.sqrt d) :=
  (norm_le_vecEuclideanNorm β).trans (hβ.trans (le_mul_of_one_le_right (by norm_num) (le_max_left _ _)))

end IsotropicDrift.Foundations.Clearing
