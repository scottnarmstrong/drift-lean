/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBounds.VolumeNorm
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# Unnormalized against volume-normalized `L^{2d}` norms on a subset of a ball

`vecLpNorm_le_avg`: `‖g‖_{L^{2d}(D)} ≤ ω_d^{1/(2d)} r^{1/2} ‖g‖_{L̲^{2d}(D)}` for `D ⊆ B_r(c)`
(Section 11: the pass test is stated with `L̲^{2d}`, `l.patch`(b) with `L^{2d}`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem vecLpNorm_le_avg (hd : 0 < d) {D : Set (PDE.Vec d)} {c : PDE.Vec d} {r : ℝ}
    (hr : 0 < r) (hD : D ⊆ eBall c r) (g : PDE.Vec d → PDE.Vec d) :
    vecLpNorm (2 * d : ℕ) D g ≤
      ENNReal.ofReal ((((volume (eBall (0 : PDE.Vec d) 1)).toReal)) ^ (1 / (2 * (d : ℝ))) * r ^ (1 / 2 : ℝ)) *
        vecAvgLpNorm (2 * d : ℕ) D g := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  unfold vecLpNorm vecAvgLpNorm avgLpNorm
  by_cases h0 : volume D = 0
  · rw [Measure.restrict_eq_zero.mpr h0]; simp
  have hvol : volume D ≤ ENNReal.ofReal (r ^ d * ((volume (eBall (0 : PDE.Vec d) 1)).toReal)) := by
    refine (measure_mono hD).trans ?_
    rw [volume_eBall_scale (0 : PDE.Vec d) c one_pos hr, div_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (volume_eBall_ne_top _ _)]
  have hfin : volume D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr hfin)]
  have hexp : (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal = 1 / (2 * (d : ℝ)) := by
    simp
  rw [hexp, smul_eq_mul]
  have hD0 : volume D ≠ 0 := h0
  have hcancel : (volume D)⁻¹ ^ (1 / (2 * (d : ℝ))) * (volume D) ^ (1 / (2 * (d : ℝ))) = 1 := by
    rw [← ENNReal.mul_rpow_of_ne_zero (ENNReal.inv_ne_zero.mpr hfin) hD0, ENNReal.inv_mul_cancel hD0 hfin,
      ENNReal.one_rpow]
  have hmain : eLpNorm (fun x => PDE.vecEuclideanNorm (g x)) (2 * d : ℕ) (volume.restrict D) =
      (volume D) ^ (1 / (2 * (d : ℝ))) *
        ((volume D)⁻¹ ^ (1 / (2 * (d : ℝ))) *
          eLpNorm (fun x => PDE.vecEuclideanNorm (g x)) (2 * d : ℕ) (volume.restrict D)) := by
    rw [← mul_assoc, mul_comm ((volume D) ^ _), hcancel, one_mul]
  have hc : (volume D) ^ (1 / (2 * (d : ℝ))) ≤
      ENNReal.ofReal ((((volume (eBall (0 : PDE.Vec d) 1)).toReal)) ^ (1 / (2 * (d : ℝ))) * r ^ (1 / 2 : ℝ)) := by
    calc (volume D) ^ (1 / (2 * (d : ℝ))) ≤ (ENNReal.ofReal (r ^ d * ((volume (eBall (0 : PDE.Vec d) 1)).toReal))) ^
        (1 / (2 * (d : ℝ))) := by gcongr
      _ = ENNReal.ofReal ((((volume (eBall (0 : PDE.Vec d) 1)).toReal)) ^ (1 / (2 * (d : ℝ))) * r ^ (1 / 2 : ℝ)) := by
        have hω : (0 : ℝ) ≤ (volume (eBall (0 : PDE.Vec d) 1)).toReal := ENNReal.toReal_nonneg
        have hrd : 0 ≤ r ^ d * ((volume (eBall (0 : PDE.Vec d) 1)).toReal) := mul_nonneg (pow_nonneg hr.le d) hω
        have hexp0 : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) := by positivity
        rw [ENNReal.ofReal_rpow_of_nonneg hrd hexp0]
        congr 1
        rw [Real.mul_rpow (by positivity) hω,
          ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        have : (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 := by field_simp
        rw [this]
        ring
  calc eLpNorm (fun x => PDE.vecEuclideanNorm (g x)) (2 * d : ℕ) (volume.restrict D)
      = (volume D) ^ (1 / (2 * (d : ℝ))) *
        ((volume D)⁻¹ ^ (1 / (2 * (d : ℝ))) *
          eLpNorm (fun x => PDE.vecEuclideanNorm (g x)) (2 * d : ℕ) (volume.restrict D)) := hmain
    _ ≤ _ := mul_le_mul_left hc _

end IsotropicDrift.Construction

end
