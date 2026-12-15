/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Holes.ComponentTopology
import PDEFoundation.Measure.BallVolume

/-!
# Unnormalizing the patch gradient estimates

The norm conversion for Section 11 turns the two normalized
terms of t.gradient into the appropriate plain norms.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE PoincareForms

variable {d : ℕ}

private theorem patch_eBall_volume_real (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (eBall x r) = ENNReal.ofReal
      ((volume (euclideanBall (0 : Vec d) 1)).toReal * r ^ d) := by
  have he : eBall x r = euclideanBall x r :=
    Set.ext fun _ => (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm
  rw [he, ← mul_comm, ← volume_euclideanBall_toReal_eq_unit_mul_of_pos x hr]
  exact (ENNReal.ofReal_toReal (volume_euclideanBall_ne_top x hr.le)).symm

/-- Conversion at exponent `2d` from the normalized estimate on a ball
and its double to the plain estimate of Section 11. -/
theorem patch_ball_denormalize (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (r : ℝ), 0 < r → ∀ T : ℝ≥0∞,
      ∀ f g h : Vec d → ℝ,
      let U := eBall x r
      let V := eBall x (2 * r)
      avgLpNorm (2 * d : ℕ) U g ≤ T *
        (avgLpNorm 2 V f + avgLpNorm (2 * d : ℕ) V h) →
      eLpNorm g (2 * d : ℕ) (volume.restrict U) ≤ T *
        (ENNReal.ofReal (C * r ^ (-((d : ℝ) - 1) / 2)) * eLpNorm f 2 (volume.restrict V) +
          eLpNorm h (2 * d : ℕ) (volume.restrict V)) := by
  let W := (volume (euclideanBall (0 : Vec d) 1)).toReal
  let e : ℝ := (1 / (2 * (d : ℝ)))
  let C := W ^ e * (W * (2 : ℝ) ^ d) ^ (-(1 / 2 : ℝ))
  have hW : 0 < W := volume_euclideanBall_toReal_pos _ zero_lt_one
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hW2 : 0 < W * (2 : ℝ) ^ d := mul_pos hW (by positivity)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hW _) (Real.rpow_pos_of_pos hW2 _)
  refine ⟨C, hC, ?_⟩
  intro x r hr T f g h U V hnorm
  let q : ℝ≥0∞ := (2 * d : ℕ)
  have hq : (1 / q).toReal = e := by
    simp only [q, e, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
    push_cast
    rfl
  have htwo : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  have hU : volume U = ENNReal.ofReal (W * r ^ d) := patch_eBall_volume_real x hr
  have hV : volume V = ENNReal.ofReal ((W * (2 : ℝ) ^ d) * r ^ d) := by
    change volume (eBall x (2 * r)) = _
    rw [patch_eBall_volume_real x (mul_pos (by norm_num) hr), mul_pow, mul_assoc]
  have hUp : 0 < volume U := by rw [hU]; exact ENNReal.ofReal_pos.mpr (mul_pos hW (pow_pos hr _))
  have hVp : 0 < volume V := by rw [hV]; exact ENNReal.ofReal_pos.mpr (mul_pos hW2 (pow_pos hr _))
  have hUf : volume U ≠ ⊤ := hU ▸ ENNReal.ofReal_ne_top
  have hVf : volume V ≠ ⊤ := hV ▸ ENNReal.ofReal_ne_top
  have hn : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hde : (d : ℝ) * e = 1 / 2 := by dsimp [e]; field_simp
  have hUe : (volume U) ^ e = ENNReal.ofReal (W ^ e * r ^ (1 / 2 : ℝ)) := by
    rw [hU, ENNReal.ofReal_rpow_of_pos (mul_pos hW (pow_pos hr _)),
      Real.mul_rpow hW.le (pow_nonneg hr.le _),
      ← Real.rpow_natCast r d, ← Real.rpow_mul hr.le, hde]
  have hVhalf : ((volume V) ^ (1 / 2 : ℝ))⁻¹ =
      ENNReal.ofReal ((W * (2 : ℝ) ^ d) ^ (-(1 / 2 : ℝ)) * r ^ (-(d : ℝ) / 2)) := by
    rw [← ENNReal.inv_rpow, hV, ← ENNReal.ofReal_inv_of_pos (mul_pos hW2 (pow_pos hr _)),
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (mul_pos hW2 (pow_pos hr _))),
      ← Real.rpow_neg_eq_inv_rpow,
      Real.mul_rpow hW2.le (pow_nonneg hr.le _),
      ← Real.rpow_natCast r d, ← Real.rpow_mul hr.le]
    congr 2
    ring_nf
  have hfactor :
      (volume U) ^ e * ((volume V) ^ (1 / 2 : ℝ))⁻¹ =
        ENNReal.ofReal (C * r ^ (-((d : ℝ) - 1) / 2)) := by
    rw [hUe, hVhalf, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hW.le _)
      (Real.rpow_nonneg hr.le _))]
    congr 1
    calc
      _ = C * (r ^ (1 / 2 : ℝ) * r ^ (-(d : ℝ) / 2)) := by dsimp only [C]; ring
      _ = _ := by
        rw [← Real.rpow_add hr]
        congr 2
        ring
  have hfactor' : (volume U) ^ e * ((volume V) ^ e)⁻¹ ≤ 1 := by
    have hUV : U ⊆ V := eBall_mono_radius _ (by linarith only [hr])
    have hv := ENNReal.rpow_le_rpow (measure_mono (μ := volume) hUV) he
    exact (mul_le_mul_of_nonneg_right hv bot_le).trans_eq
      (ENNReal.mul_inv_cancel (ENNReal.rpow_pos_of_nonneg hVp he).ne'
        (ENNReal.rpow_ne_top_of_nonneg he hVf))
  change avgLpNorm q U g ≤ T * (avgLpNorm 2 V f + avgLpNorm q V h) at hnorm
  rw [avgLpNorm_eq_mul_eLpNorm _ hUf, avgLpNorm_eq_mul_eLpNorm 2 hVf,
    avgLpNorm_eq_mul_eLpNorm q hVf, hq, htwo, ENNReal.inv_rpow, ENNReal.inv_rpow,
    ENNReal.inv_rpow] at hnorm
  have hmul := mul_le_mul_of_nonneg_left hnorm (show (0 : ℝ≥0∞) ≤ (volume U) ^ e from bot_le)
  rw [← mul_assoc ((volume U) ^ e), ENNReal.mul_inv_cancel
    (ENNReal.rpow_pos_of_nonneg hUp he).ne' (ENNReal.rpow_ne_top_of_nonneg he hUf), one_mul] at hmul
  refine hmul.trans ?_
  calc
    _ = T * (((volume U) ^ e * ((volume V) ^ (1 / 2 : ℝ))⁻¹) *
        eLpNorm f 2 (volume.restrict V) +
      ((volume U) ^ e * ((volume V) ^ e)⁻¹) * eLpNorm h q (volume.restrict V)) := by
      rw [mul_left_comm ((volume U) ^ e), mul_add]
      congr 2 <;> rw [mul_assoc]
    _ ≤ _ := by
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        ((mul_le_mul_of_nonneg_right hfactor' bot_le).trans_eq (one_mul _))) bot_le

end IsotropicDrift.Foundations.PatchCore
