/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBounds.VolumeNorm
public import IsotropicDrift.Foundations.UpdatePartition.TrialNorm
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# Plain and normalized `L^{2d}` norms on a ball

`‖F‖_{L^{2d}(B_s(x))} = ω_d^{1/(2d)} s^{1/2} ‖F‖_{L̲^{2d}(B_s(x))}`, and the division by a
scale `S` in an inequality of extended reals.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The volume of the unit ball, as a real number (the constant of `unitBallVolume`, whose body
is not exposed). -/
@[expose] noncomputable def ballVolConst (d : ℕ) : ℝ := (volume (eBall (0 : PDE.Vec d) 1)).toReal

theorem ballVolConst_nonneg (d : ℕ) : 0 ≤ ballVolConst d := ENNReal.toReal_nonneg

/-- The plain norm on a ball is `ω_d^{1/(2d)} s^{1/2}` times the normalized one. -/
theorem vecLpNorm_eBall_eq (hd : 0 < d) {x : PDE.Vec d} {s : ℝ} (hs : 0 < s)
    (F : PDE.Vec d → PDE.Vec d) :
    vecLpNorm (2 * d : ℕ) (eBall x s) F =
      ENNReal.ofReal ((ballVolConst d) ^ (1 / (2 * (d : ℝ))) * s ^ (1 / 2 : ℝ)) *
        vecAvgLpNorm (2 * d : ℕ) (eBall x s) F := by
  rw [to_normed_update_ball hs]
  congr 1
  have hvol : volume (eBall x s) = ENNReal.ofReal (s ^ d * ballVolConst d) := by
    rw [volume_eBall_scale (0 : PDE.Vec d) x one_pos hs, div_one, ballVolConst,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (volume_eBall_ne_top _ _)]
  have hexp : (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal = 1 / (2 * (d : ℝ)) := by
    simp
  rw [hexp, hvol]
  have hω := ballVolConst_nonneg d
  have hrd : 0 ≤ s ^ d * ballVolConst d := mul_nonneg (pow_nonneg hs.le d) hω
  have hexp0 : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hrd hexp0]
  congr 1
  rw [Real.mul_rpow (by positivity) hω, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  have : (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 := by
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  rw [this]
  ring

/-- `S X ≤ Y` gives `X ≤ Y / S`. -/
theorem ennreal_le_div_of_mul_le {S : ℝ} (hS : 0 < S) {X : ℝ≥0∞} {Y : ℝ}
    (h : ENNReal.ofReal S * X ≤ ENNReal.ofReal Y) : X ≤ ENNReal.ofReal (Y / S) := by
  rw [ENNReal.ofReal_div_of_pos hS]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hS)) (Or.inl ENNReal.ofReal_ne_top)).mpr
    (by rwa [mul_comm])

end IsotropicDrift.Construction

end
