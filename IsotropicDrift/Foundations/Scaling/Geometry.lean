/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Interior

/-! # Balls and cubes

The manuscript defines an open cube by its centre and side length at
Section 1 of an earlier version. EllipticRegularityLean's centred axis cube uses the half-side instead.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE

open scoped Pointwise

variable {d : ℕ}

/-- The open cube of side length `R` centred at `c`. -/
def cube (c : Vec d) (R : ℝ) : Set (Vec d) :=
  centeredAxisCube c (R / 2)

/-- The ball with radius half the side length is inscribed in the cube. -/
theorem euclideanBall_subset_cube (c : Vec d) {R : ℝ} (hR : 0 < R) :
    euclideanBall c (R / 2) ⊆ cube c R := by
  rw [cube, centeredAxisCube_eq_metric_ball c (half_pos hR)]
  exact euclideanBall_subset_supBall (half_pos hR)

/-- The Euclidean ball through the vertices of the cube contains its interior. -/
theorem cube_subset_euclideanBall (hd : 0 < d) (c : Vec d) {R : ℝ} (hR : 0 < R) :
    cube c R ⊆ euclideanBall c (Real.sqrt d * (R / 2)) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs := Real.sqrt_pos.mpr hd'
  intro x hx
  rw [cube, centeredAxisCube_eq_metric_ball c (half_pos hR), Metric.mem_ball,
    dist_eq_norm] at hx
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hs (half_pos hR))).mpr
    ((vecEuclideanNorm_le_sqrt_natCast_mul_norm (x - c)).trans_lt
      (mul_lt_mul_of_pos_left hx hs))

/-- Positive scaling followed by translation sends the unit ball to the physical ball. -/
theorem translateSet_smul_unitBall (c : Vec d) {R : ℝ} (hR : 0 < R) :
    translateSet c (R • euclideanBall (0 : Vec d) 1) = euclideanBall c R :=
  (euclideanBall_eq_translateSet_smul_unit_of_pos c hR).symm

/-- Positive scaling followed by translation sends the unit-side cube to the physical cube. -/
theorem translateSet_smul_unitCube (c : Vec d) {R : ℝ} (hR : 0 < R) :
    translateSet c (R • cube (0 : Vec d) 1) = cube c R := by
  rw [cube, cube, centeredAxisCube_eq_metric_ball _ (by norm_num : 0 < (1 : ℝ) / 2),
    centeredAxisCube_eq_metric_ball _ (half_pos hR)]
  ext x
  rw [mem_translateSet_iff_sub_mem, Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne',
    Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_eq_norm, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul]
  rw [div_lt_iff₀ hR]
  rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]

end IsotropicDrift.Foundations.Scaling
