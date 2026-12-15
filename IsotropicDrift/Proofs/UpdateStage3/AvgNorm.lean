/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateStage3.Poincare

/-!
# The normalized `L²` norm against the squared integral

`stage3_sq_integral_le_of_avgLpNorm`: if `‖f‖_{L̲²(S)} ≤ b` then `∫_S f² ≤ |S| b²`
(used for the first bound of `e.upd.H`, Section 11).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- From the normalized `L²` bound to the integral of the square. -/
theorem stage3_sq_integral_le_of_avgLpNorm {S : Set (Vec d)} {f : Vec d → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h0 : volume S ≠ 0) (ht : volume S ≠ ⊤)
    (hf : AEStronglyMeasurable f (volume.restrict S))
    (h : avgLpNorm 2 S f ≤ ENNReal.ofReal b) :
    ∫ x in S, f x ^ 2 ≤ volume.real S * b ^ 2 := by
  have hvr : 0 < volume.real S := ENNReal.toReal_pos h0 ht
  have hs : avgLpNorm 2 S f = (volume S)⁻¹ ^ ((1 : ℝ≥0∞) / 2).toReal • eLpNorm f 2 (volume.restrict S) := by
    unfold avgLpNorm
    exact eLpNorm_smul_measure_of_ne_top (f := f) (μ := volume.restrict S) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) _ hf
  have hne : (volume S)⁻¹ ^ (1 / (2 : ℝ)) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.inv_pos.mpr ht) (ENNReal.inv_ne_top.mpr h0)).ne'
  have hne' : (volume S)⁻¹ ^ (1 / (2 : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.inv_ne_top.mpr h0)
  have h1 : (volume S)⁻¹ ^ (1 / (2 : ℝ)) * eLpNorm f 2 (volume.restrict S) ≤ ENNReal.ofReal b := by
    have h1 := h
    rw [hs, smul_eq_mul] at h1
    have e : ((1 : ℝ≥0∞) / 2).toReal = 1 / 2 := by
      rw [ENNReal.toReal_div]; norm_num
    rwa [e] at h1
  have hmain : eLpNorm f 2 (volume.restrict S) ≤ (volume S) ^ (1 / (2 : ℝ)) * ENNReal.ofReal b := by
    have h2 := (ENNReal.mul_le_iff_le_inv hne hne').mp h1
    have ha : ((volume S)⁻¹ ^ (1 / (2 : ℝ)))⁻¹ = (volume S) ^ (1 / (2 : ℝ)) := by
      rw [ENNReal.inv_rpow, inv_inv]
    rwa [ha] at h2
  have hlt : eLpNorm f 2 (volume.restrict S) < ⊤ :=
    lt_of_le_of_lt hmain (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ht) ENNReal.ofReal_lt_top)
  have hmem : MemLp f 2 (volume.restrict S) := hlt
  have h3 := stage3_sq_toReal_eLpNorm hmem
  rw [← h3]
  have h4 : (eLpNorm f 2 (volume.restrict S)).toReal ≤ Real.sqrt (volume.real S) * b := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ht)
      ENNReal.ofReal_ne_top) hmain
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hb] at this
    rwa [← Real.sqrt_eq_rpow] at this
  calc (eLpNorm f 2 (volume.restrict S)).toReal ^ 2
      ≤ (Real.sqrt (volume.real S) * b) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg h4 2
    _ = volume.real S * b ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hvr.le]

end IsotropicDrift.UpdateStage3
