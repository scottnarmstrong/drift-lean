/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Foundations.Poincare.RoundAnnulus
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Neumann.AnnulusPoincare
import PDEFoundation.Measure.AffineVolume

/-!
# Volume factors in the annular current bounds

The passage to sums of unnormalized (2d)-th powers in
Section 11 uses the fixed ratio of the two annular volumes.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

private theorem eAnnulus_eq_roundAnnulus (z : Vec d) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) : eAnnulus z a b = roundAnnulus z a b :=
  Set.ext fun _ => (mem_roundAnnulus ha hb).symm

private theorem volume_eAnnulus_pos (hd : 0 < d) (z : Vec d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : 0 < volume (eAnnulus z a b) := by
  rw [eAnnulus_eq_roundAnnulus z ha (ha.trans_lt hab)]
  exact volume_roundAnnulus_pos hd z ha hab

private theorem volume_eAnnulus_lt_top (z : Vec d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : volume (eAnnulus z a b) < ∞ := by
  rw [eAnnulus_eq_roundAnnulus z ha (ha.trans_lt hab)]
  exact volume_roundAnnulus_lt_top z a (ha.trans hab.le)

private theorem volume_eAnnulus_scale (z : Vec d) {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    volume (eAnnulus z (a * R) (b * R)) =
      ENNReal.ofReal (R ^ d) * volume (eAnnulus (0 : Vec d) a b) := by
  change volume (Neumann.roundAnnulus z (a * R) (b * R)) =
    ENNReal.ofReal (R ^ d) * volume (Neumann.roundAnnulus (0 : Vec d) a b)
  rw [mul_comm a R, mul_comm b R, ← Neumann.translate_roundAnnulus, ← Neumann.smul_roundAnnulus_zero hR,
    volume_translateSet_eq, volume_smul_set_of_nonneg hR.le]

private theorem vecLpNorm_eq_mul_avgLpNorm {U : Set (Vec d)}
    (hU : 0 < volume U) (hU' : volume U < ∞) (p : ℝ≥0∞) (F : Vec d → Vec d) :
    vecLpNorm p U F = volume U ^ (1 / p).toReal * vecAvgLpNorm p U F := by
  rw [vecAvgLpNorm, PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hU'.ne, ← mul_assoc,
    ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
    ENNReal.mul_inv_cancel hU.ne' hU'.ne, ENNReal.one_rpow, one_mul, vecLpNorm]

/-- The annular comparison used to sum unnormalized (2d)-th powers at
Section 11. The constant is chosen before the radii and fields. -/
theorem exists_clearAnnulus_lp_conversion (hd : 0 < d) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      ∀ (w F : Vec d → Vec d) (A : ℝ≥0∞),
      vecAvgLpNorm (4 * d : ℕ) (clearAplus z R) w ≤
        A * vecAvgLpNorm (2 * d : ℕ) (clearA z R) F →
      vecLpNorm (2 * d : ℕ) (clearAplus z R) w ≤
        (C * A) * vecLpNorm (2 * d : ℕ) (clearA z R) F := by
  let V := volume (clearA (0 : Vec d) 1)
  let Vp := volume (clearAplus (0 : Vec d) 1)
  let p : ℝ≥0∞ := (2 * d : ℕ)
  let a : ℝ := (1 / p).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hV : 0 < V := by
    dsimp [V, clearA]
    exact volume_eAnnulus_pos hd _ (by norm_num) (by norm_num)
  have hVt : V < ∞ := by
    dsimp [V, clearA]
    exact volume_eAnnulus_lt_top _ (by norm_num) (by norm_num)
  have hVpt : Vp < ∞ := by
    dsimp [Vp, clearAplus]
    exact volume_eAnnulus_lt_top _ (by norm_num) (by norm_num)
  let C := (Vp * V⁻¹) ^ a
  refine ⟨C, (ENNReal.rpow_ne_top_of_nonneg ha
    (ENNReal.mul_ne_top hVpt.ne (ENNReal.inv_ne_top.mpr hV.ne'))).lt_top, ?_⟩
  intro z R hR w F A h
  have hAt : volume (clearA z R) < ∞ := volume_eAnnulus_lt_top _
    (by positivity) (by linarith only [hR])
  have hApt : volume (clearAplus z R) < ∞ := volume_eAnnulus_lt_top _
    (by positivity) (by linarith only [hR])
  have hA : 0 < volume (clearA z R) := volume_eAnnulus_pos hd _
    (by positivity) (by linarith only [hR])
  have hAp : 0 < volume (clearAplus z R) := volume_eAnnulus_pos hd _
    (by positivity) (by linarith only [hR])
  have hpp : p ≤ (↑(4 * d) : ℝ≥0∞) := by
    change (↑(2 * d) : ℝ≥0∞) ≤ ↑(4 * d)
    exact_mod_cast (show 2 * d ≤ 4 * d by omega)
  have hcmp := (PoincareForms.avgLpNorm_mono_exponent hpp hAp hApt
      (fun x => vecEuclideanNorm (w x))).trans h
  have hscale : volume (clearAplus z R) = (Vp * V⁻¹) * volume (clearA z R) := by
    change volume (eAnnulus z (1.08 * R) (1.62 * R)) =
      _ * volume (eAnnulus z (1.10 * R) (1.60 * R))
    rw [volume_eAnnulus_scale z hR 1.08 1.62, volume_eAnnulus_scale z hR 1.10 1.60]
    have hVeq : volume (eAnnulus (0 : Vec d) 1.10 1.60) = V := by
      simp only [V, clearA, mul_one]
    have hVpeq : volume (eAnnulus (0 : Vec d) 1.08 1.62) = Vp := by
      simp only [Vp, clearAplus, mul_one]
    rw [hVeq, hVpeq]
    calc
      _ = ENNReal.ofReal (R ^ d) * Vp * (V * V⁻¹) := by
        rw [ENNReal.mul_inv_cancel hV.ne' hVt.ne, mul_one]
      _ = _ := by ac_rfl
  change vecLpNorm p (clearAplus z R) w ≤ (C * A) * vecLpNorm p (clearA z R) F
  rw [vecLpNorm_eq_mul_avgLpNorm hAp hApt, vecLpNorm_eq_mul_avgLpNorm hA hAt]
  calc
    _ ≤ volume (clearAplus z R) ^ a *
        (A * vecAvgLpNorm p (clearA z R) F) := mul_le_mul_right hcmp _
    _ = _ := by
      rw [hscale, ENNReal.mul_rpow_of_nonneg _ _ ha]
      change C * volume (clearA z R) ^ a * (A * vecAvgLpNorm p (clearA z R) F) =
        (C * A) * (volume (clearA z R) ^ a * vecAvgLpNorm p (clearA z R) F)
      ac_rfl

end IsotropicDrift.Construction

end
