/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Exponents
public import IsotropicDrift.Foundations.Truncation.WeightedNorm
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Weighted drift pairing and the cube normalization

The paper, Section 15.
-/

public section

open MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Foundations.RoughDrift
open IsotropicDrift.Foundations.Truncation

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U : Set (Vec d)}

/-- On a cube of side R, converting the normalized drift norm with exponent
2d to an ordinary norm costs R^{1/2}, as used at Section 15. -/
theorem drift_norm_eq_sqrt_mul_average (hd : 0 < d) (z : Vec d) {R : ℝ} (hR : 0 < R)
    (b : Vec d → ℝ) :
    eLpNorm b (driftExponent d) (volume.restrict (cube z R)) =
      ENNReal.ofReal (Real.sqrt R) * avgLpNorm (driftExponent d) (cube z R) b := by
  have hV := PoincareForms.volume_cube z hR
  have hfin := (PoincareForms.volume_cube_lt_top z hR).ne
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (1 / driftExponent d).toReal = 1 / (2 * (d : ℝ)) := by
    rw [one_div, ENNReal.toReal_inv, driftExponent, ENNReal.toReal_ofReal (by positivity), one_div]
  have he : volume (cube z R) ^ (1 / driftExponent d).toReal = ENNReal.ofReal (Real.sqrt R) := by
    rw [hV, hp, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hR.le _) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hR.le, Real.sqrt_eq_rpow]
    congr 2
    field_simp
  have hf : ENNReal.ofReal (Real.sqrt R) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hR)).ne'
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hfin, ENNReal.inv_rpow, he, ← mul_assoc,
    ENNReal.mul_inv_cancel hf ENNReal.ofReal_ne_top, one_mul]

/-- Weighted matrix Cauchy–Schwarz followed by Hölder with exponents 2d, 2,
and 2d/(d-1), as used for both drift terms at Section 15. -/
theorem abs_integral_weighted_drift_le (hd : 3 ≤ d)
    {c : Vec d → Mat d} {b F : Vec d → Vec d} {z : Vec d → ℝ}
    (hc : ∀ᵐ x ∂volume.restrict U, (symmPart (c x)).PosDef)
    (hb : MemLp (fun x => fluxMagnitude (c x) (b x)) (driftExponent d) (volume.restrict U))
    (hF : MemLp (fun x => formMagnitude (symmPart (c x)) (F x)) 2 (volume.restrict U))
    (hz : MemLp z (testExponent d) (volume.restrict U))
    (hI : IntegrableOn (fun x => vecDot (b x) (F x) * z x) U) :
    |∫ x in U, vecDot (b x) (F x) * z x| ≤
      (eLpNorm (fun x => fluxMagnitude (c x) (b x)) (driftExponent d) (volume.restrict U)).toReal *
        (eLpNorm (fun x => formMagnitude (symmPart (c x)) (F x)) 2 (volume.restrict U)).toReal *
          (eLpNorm z (testExponent d) (volume.restrict U)).toReal := by
  let B : Vec d → ℝ := fun x => fluxMagnitude (c x) (b x)
  let A : Vec d → ℝ := fun x => formMagnitude (symmPart (c x)) (F x)
  let : ENNReal.HolderTriple (driftExponent d) (testExponent d) 2 :=
    holderTriple_drift_test hd
  have hBz : MemLp (fun x => B x * |z x|) 2 (volume.restrict U) := hb.fun_mul hz.norm
  have hBz' : eLpNorm (fun x => B x * |z x|) 2 (volume.restrict U) ≤
      eLpNorm B (driftExponent d) (volume.restrict U) * eLpNorm z (testExponent d) (volume.restrict U) := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm
      (p := driftExponent d) (q := testExponent d) (r := 2) (· * ·) 1 continuous_mul
      hb.aestronglyMeasurable hz.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => by rw [nnnorm_mul, one_mul])
    change eLpNorm (fun x => B x * |z x|) 2 (volume.restrict U) ≤
      eLpNorm B (driftExponent d) (volume.restrict U) * eLpNorm z (testExponent d) (volume.restrict U)
    rw [← eLpNorm_norm _ hz.aestronglyMeasurable]
    simpa only [Real.norm_eq_abs, ENNReal.coe_one, one_mul] using h
  have hPair : (∫ x in U, |vecDot (b x) (F x) * z x|) ≤ ∫ x in U, (B x * |z x|) * A x := by
    apply integral_mono_ae hI.abs (hBz.integrable_mul hF)
    filter_upwards [hc] with x hx
    change |vecDot (b x) (F x) * z x| ≤ (B x * |z x|) * A x
    rw [abs_mul]
    have h := abs_vecDot_le_formMagnitude hx (b x) (F x)
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by dsimp only [A, B, fluxMagnitude]; ac_rfl)
  have hBase := RoughDrift.abs_integral_mul_le hBz hF
  have hBound := ENNReal.toReal_mono (ENNReal.mul_ne_top hb.eLpNorm_ne_top hz.eLpNorm_ne_top) hBz'
  rw [ENNReal.toReal_mul] at hBound
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  refine hPair.trans ((le_abs_self _).trans (hBase.trans ?_))
  exact (mul_le_mul_of_nonneg_right hBound ENNReal.toReal_nonneg).trans_eq (by ring)

end IsotropicDrift.Foundations.DirichletCore
