/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.EBall
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.UpdateOverlapSup.Interpolation

/-!
# Interpolation between balls in the volume-normalized norms

Section 11, "(interpolation, Young)", on `B_ε(y) ⊆ V_2`: for `‖v‖ ≤ a` a.e. on
`B_ε(y)`, `‖v‖_{L̲²(B_ε(y))} ≤ a^{1-q/2} ((|V_2|/|B_ε|)^{1/q} ‖v‖_{L̲^q(V_2)})^{q/2}`, and
`(|V_2|/|B_ε|)^{1/q} = (T/ε)^{d/q}` for balls of radii `T` and `ε`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- A normalized norm on a ball is at most `(T/ε)^{d/q}` times the normalized norm on a containing
ball of radius `T`. -/
theorem ovSup_avg_ball_transfer {y z : Vec d} {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hsub : eBall y ε ⊆ eBall z T) {q : ℝ} (hq : 0 < q) (v : Vec d → ℝ) :
    avgLpNorm (ENNReal.ofReal q) (eBall y ε) v ≤
      ENNReal.ofReal ((T / ε) ^ ((d : ℝ) / q)) *
        avgLpNorm (ENNReal.ofReal q) (eBall z T) v := by
  have h1t := Foundations.HarnackCore.volume_eBall_ne_top y hε
  have h2t := Foundations.HarnackCore.volume_eBall_ne_top z hT
  rw [Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm _ h1t,
    Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm _ h2t]
  have hexp : (1 / ENNReal.ofReal q).toReal = q⁻¹ := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le]
  rw [hexp]
  have hvol : volume (eBall z T) = ENNReal.ofReal ((T / ε) ^ d) * volume (eBall y ε) :=
    Construction.volume_eBall_scale y z hε hT
  set c : ℝ≥0∞ := ENNReal.ofReal ((T / ε) ^ d) with hc
  have hTε : 0 < (T / ε) ^ d := pow_pos (div_pos hT hε) d
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hTε).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hfac : (volume (eBall y ε))⁻¹ = c * (volume (eBall z T))⁻¹ := by
    rw [hvol, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), ← mul_assoc,
      ENNReal.mul_inv_cancel hc0 hct, one_mul]
  have hcq : c ^ q⁻¹ = ENNReal.ofReal ((T / ε) ^ ((d : ℝ) / q)) := by
    rw [hc, ENNReal.ofReal_rpow_of_pos hTε, ← Real.rpow_natCast, ← Real.rpow_mul
      (div_pos hT hε).le, div_eq_mul_inv (d : ℝ)]
  rw [hfac, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq.le), hcq, mul_assoc]
  exact mul_le_mul' le_rfl
    (mul_le_mul' le_rfl (eLpNorm_mono_measure v (Measure.restrict_mono_set _ hsub)))

/-- **Interpolation between balls** (Section 11). -/
theorem ovSup_avg_interpolation {y z : Vec d} {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hsub : eBall y ε ⊆ eBall z T) {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) {v : Vec d → ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict (eBall y ε))) {a : ℝ≥0∞}
    (ha : ∀ᵐ x ∂volume.restrict (eBall y ε), ‖v x‖ₑ ≤ a) :
    avgLpNorm 2 (eBall y ε) v ≤
      a ^ (1 - q / 2) * (ENNReal.ofReal ((T / ε) ^ ((d : ℝ) / q)) *
        avgLpNorm (ENNReal.ofReal q) (eBall z T) v) ^ (q / 2) := by
  have h := ovSup_eLpNorm_two_le (μ := (volume (eBall y ε))⁻¹ • volume.restrict (eBall y ε))
    (hv.smul_measure _) hq0 hq2 (Measure.ae_smul_measure ha _)
  refine h.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by positivity)))
  exact ovSup_avg_ball_transfer hε hT hsub hq0 v

end IsotropicDrift.UpdateOverlap

end
