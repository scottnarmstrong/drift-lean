/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall

/-! # Moving a point radially onto a sphere (Section 9)

"A point of `B_1 ∩ E ∩ O_β`, moved radially away from `x_β` to `∂O_β`, moves by at most `ℓ/2` and
lands in `S`." For `x ≠ x_β` and `w > 0` the radial image of `x` on the sphere of radius `w` about
`x_β` is `x_β + (w / |x - x_β|) (x - x_β)`; it is at Euclidean distance `|w - |x - x_β||` from `x`.
-/

public section

open PDE

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- The radial image of `x` on the sphere of radius `w` about `xβ`. -/
@[expose] noncomputable def radialToSphere (xβ : Vec d) (w : ℝ) (x : Vec d) : Vec d :=
  xβ + (w / vecEuclideanNorm (x - xβ)) • (x - xβ)

theorem vecEuclideanNorm_radialToSphere_sub_center {xβ x : Vec d} (hx : x ≠ xβ) {w : ℝ}
    (hw : 0 < w) : vecEuclideanNorm (radialToSphere xβ w x - xβ) = w := by
  have hr : 0 < vecEuclideanNorm (x - xβ) :=
    vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [radialToSphere, add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_pos (div_pos hw hr)]
  field_simp

/-- The radial move changes the point by exactly `|w - |x - xβ||`. -/
theorem vecEuclideanNorm_radialToSphere_sub {xβ x : Vec d} (hx : x ≠ xβ) (w : ℝ) :
    vecEuclideanNorm (radialToSphere xβ w x - x) = |w - vecEuclideanNorm (x - xβ)| := by
  have hr : 0 < vecEuclideanNorm (x - xβ) :=
    vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have e : radialToSphere xβ w x - x = (w / vecEuclideanNorm (x - xβ) - 1) • (x - xβ) := by
    rw [radialToSphere, sub_smul, one_smul]
    abel
  rw [e, vecEuclideanNorm_smul]
  have : (w / vecEuclideanNorm (x - xβ) - 1) * vecEuclideanNorm (x - xβ) =
      w - vecEuclideanNorm (x - xβ) := by
    field_simp
  calc |w / vecEuclideanNorm (x - xβ) - 1| * vecEuclideanNorm (x - xβ)
      = |(w / vecEuclideanNorm (x - xβ) - 1) * vecEuclideanNorm (x - xβ)| := by
        rw [abs_mul, abs_of_pos hr]
    _ = |w - vecEuclideanNorm (x - xβ)| := by rw [this]

/-- A point at distance at least `w - δ` from `xβ` moves by at most `δ` to the sphere of radius `w`
(if it is inside the ball of radius `w`). -/
theorem vecEuclideanNorm_radialToSphere_sub_le {xβ x : Vec d} (hx : x ≠ xβ) {w δ : ℝ}
    (h1 : w - δ ≤ vecEuclideanNorm (x - xβ)) (h2 : vecEuclideanNorm (x - xβ) ≤ w) :
    vecEuclideanNorm (radialToSphere xβ w x - x) ≤ δ := by
  rw [vecEuclideanNorm_radialToSphere_sub hx, abs_of_nonneg (by linarith)]
  linarith

end IsotropicDrift.Foundations
