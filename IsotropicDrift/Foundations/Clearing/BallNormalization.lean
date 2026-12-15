/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.EuclideanBall
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Measure.BallVolume
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Change between ordinary norms and averages over a double -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE

variable {d : ℕ}

theorem volume_double_rpow (z : Vec d) {b : ℝ} (hb : 0 < b) (α : ℝ) (hα : 0 ≤ α) :
    volume (euclideanBall z (2 * b)) ^ α =
      volume (euclideanBall (0 : Vec d) 2) ^ α * ENNReal.ofReal (b ^ ((d : ℝ) * α)) := by
  rw [volume_euclideanBall_eq_unit_mul_of_pos z (mul_pos (by norm_num) hb),
    volume_euclideanBall_eq_unit_mul_of_pos (0 : Vec d) (by norm_num : (0 : ℝ) < 2),
    mul_pow, ENNReal.ofReal_mul (by positivity)]
  rw [show ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal (b ^ d) *
      volume (euclideanBall (0 : Vec d) 1) =
    (ENNReal.ofReal ((2 : ℝ) ^ d) * volume (euclideanBall (0 : Vec d) 1)) *
      ENNReal.ofReal (b ^ d) by ac_rfl,
    ENNReal.mul_rpow_of_nonneg _ _ hα, ENNReal.ofReal_pow hb.le, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, ← ENNReal.ofReal_rpow_of_nonneg hb.le (by positivity)]

private theorem avgLpNorm_indicator_of_subset {B W : Set (Vec d)}
    (hW : MeasurableSet W) (hWB : W ⊆ B) (hBt : volume B ≠ ∞)
    (f : Vec d → ℝ) {p : ℝ} (hp : 0 < p) :
    avgLpNorm (ENNReal.ofReal p) B (W.indicator f) =
      (volume B)⁻¹ ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) (volume.restrict W) := by
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hBt,
    eLpNorm_indicator_eq_eLpNorm_restrict hW, Measure.restrict_restrict hW,
    inter_eq_self_of_subset_left hWB, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hp.le]
  simp only [one_div]

/-- The scalar-to-gradient scaling in Section 8.
A bound in ordinary norms becomes a radius-linear bound when both
zero extensions are averaged over the child double. -/
theorem avgLpNorm_on_double_le_of_scaled_bound (z : Vec d) {b s q : ℝ}
    (hb : 0 < b) (hs : 0 < s) (hsq : s ≤ q) {W : Set (Vec d)}
    (hW : MeasurableSet W) (hWB : W ⊆ euclideanBall z (2 * b))
    {f F : Vec d → ℝ} {C : ℝ≥0∞}
    (hBound : eLpNorm F (ENNReal.ofReal q) (volume.restrict W) ≤
      C * ENNReal.ofReal (b ^ (1 + (d : ℝ) * (1 / q - 1 / s))) *
        eLpNorm f (ENNReal.ofReal s) (volume.restrict W)) :
    avgLpNorm (ENNReal.ofReal q) (euclideanBall z (2 * b)) (W.indicator F) ≤
      (C * volume (euclideanBall (0 : Vec d) 2) ^ (1 / s - 1 / q)) *
        ENNReal.ofReal b *
        avgLpNorm (ENNReal.ofReal s) (euclideanBall z (2 * b)) (W.indicator f) := by
  let B := euclideanBall z (2 * b)
  let w := volume B
  let δ := 1 / s - 1 / q
  have hδ : 0 ≤ δ := sub_nonneg.mpr (one_div_le_one_div_of_le hs hsq)
  have hb₂ : 0 < 2 * b := mul_pos (by norm_num) hb
  have hwt : w ≠ ∞ := volume_euclideanBall_ne_top _ hb₂.le
  have hw₀ : w ≠ 0 := (volume_euclideanBall_pos _ hb₂).ne'
  have hq := hs.trans_le hsq
  rw [avgLpNorm_indicator_of_subset hW hWB hwt F hq,
    avgLpNorm_indicator_of_subset hW hWB hwt f hs]
  have hinv : w⁻¹ ^ (1 / q) = w ^ δ * w⁻¹ ^ (1 / s) := by
    rw [ENNReal.inv_rpow, ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg,
      ← ENNReal.rpow_add _ _ hw₀ hwt]
    congr 1
    dsimp only [δ]
    ring
  have hscaled :
      w ^ δ * ENNReal.ofReal (b ^ (1 + (d : ℝ) * (1 / q - 1 / s))) =
        volume (euclideanBall (0 : Vec d) 2) ^ δ * ENNReal.ofReal b := by
    change volume (euclideanBall z (2 * b)) ^ δ * _ = _
    rw [volume_double_rpow z hb δ hδ, mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _), ← Real.rpow_add hb]
    have he : (d : ℝ) * δ + (1 + (d : ℝ) * (1 / q - 1 / s)) = 1 := by
      dsimp only [δ]
      ring
    rw [he, Real.rpow_one]
  calc
    _ ≤ w⁻¹ ^ (1 / q) * (C * ENNReal.ofReal (b ^ (1 + (d : ℝ) * (1 / q - 1 / s))) *
        eLpNorm f (ENNReal.ofReal s) (volume.restrict W)) := mul_le_mul_right hBound _
    _ = _ := by
      rw [hinv]
      rw [show w ^ δ * w⁻¹ ^ (1 / s) * (C *
          ENNReal.ofReal (b ^ (1 + (d : ℝ) * (1 / q - 1 / s))) *
          eLpNorm f (ENNReal.ofReal s) (volume.restrict W)) =
        (w ^ δ * ENNReal.ofReal (b ^ (1 + (d : ℝ) * (1 / q - 1 / s)))) *
          (C * (w⁻¹ ^ (1 / s) * eLpNorm f (ENNReal.ofReal s) (volume.restrict W))) by ac_rfl,
        hscaled]
      change ((volume (euclideanBall (0 : Vec d) 2) ^ δ) * ENNReal.ofReal b) *
        (C * (w⁻¹ ^ (1 / s) * eLpNorm f (ENNReal.ofReal s) (volume.restrict W))) =
        (C * volume (euclideanBall (0 : Vec d) 2) ^ δ) * ENNReal.ofReal b *
          (w⁻¹ ^ (1 / s) * eLpNorm f (ENNReal.ofReal s) (volume.restrict W))
      ac_rfl

end IsotropicDrift.Foundations.Clearing
