/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Measure.BallVolume
import PDEFoundation.Measure.NormalizedLp

/-!
# The volume factor at exponent 2d

The conversions between the ordinary norm in (T2) and the normalized
Harnack norm in Section 13, use the square root of the ball
radius. The same volume factor occurs in the weighted estimates in the paper.
-/

public section

open PDE MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

/-- The 2d-th root of the volume of a round ball is dimensional times
the square root of its radius. -/
theorem volume_ball_power_two_dim {d : ℕ} (hd : 0 < d) (c : Vec d) {r : ℝ} (hr : 0 < r) :
    (volume (euclideanBall c r)).toReal ^ (1 / (2 * (d : ℝ))) =
      (volume (euclideanBall (0 : Vec d) 1)).toReal ^ (1 / (2 * (d : ℝ))) *
        r ^ (1 / 2 : ℝ) := by
  rw [volume_euclideanBall_toReal_eq_unit_mul_of_pos c hr,
    Real.mul_rpow (pow_nonneg hr.le _) ENNReal.toReal_nonneg, mul_comm,
    ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  congr 2
  have hdc : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  field_simp

/-- Normalized and ordinary L²ᵈ norms on a ball differ by the square-root
radius factor used in Section 13. -/
theorem ordinary_norm_two_dim_eq_ball_factor {d : ℕ} (hd : 0 < d) (c : Vec d) {r : ℝ}
    (hr : 0 < r) (f : Vec d → ℝ) :
    (eLpNorm f (2 * d : ℕ) (volume.restrict (euclideanBall c r))).toReal =
      ((volume (euclideanBall (0 : Vec d) 1)).toReal ^ (1 / (2 * (d : ℝ))) *
        r ^ (1 / 2 : ℝ)) *
        (avgLpNorm (2 * d : ℕ) (euclideanBall c r) f).toReal := by
  let U := euclideanBall c r
  have he := eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn
    (volume_euclideanBall_pos c hr) (volume_euclideanBall_ne_top c hr.le).lt_top (2 * d : ℕ) f
  have h := congrArg ENNReal.toReal he
  change (eLpNorm f (2 * d : ℕ) (volume.restrict U)).toReal =
    (volume U ^ (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal *
      avgLpNorm (2 * d : ℕ) U f).toReal at h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast] at h
  push_cast at h
  rw [volume_ball_power_two_dim hd c hr] at h
  push_cast
  exact h

end IsotropicDrift.Foundations.UnitCore
