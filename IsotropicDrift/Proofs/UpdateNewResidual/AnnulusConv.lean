/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.Poincare.RoundAnnulus
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Neumann.AnnulusPoincare
import PDEFoundation.Measure.AffineVolume

/-!
# Volume factors for the `L^{4d}` annular bounds (Section 11)

The `(4d)` version of the passage from normalized to plain norms on the annuli of
`p.clearing(i)` (`exists_clearAnnulus_lp_conversion` does it with the `(2d)` norm on `A`), and
the bound of the datum `∇λ_i · (q₁ - q₂)` of the lift by `(5/R)` times the field.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

private theorem newres_eAnnulus_eq_roundAnnulus (z : Vec d) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) : eAnnulus z a b = roundAnnulus z a b :=
  Set.ext fun _ => (mem_roundAnnulus ha hb).symm

private theorem newres_volume_eAnnulus_pos (hd : 0 < d) (z : Vec d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : 0 < volume (eAnnulus z a b) := by
  rw [newres_eAnnulus_eq_roundAnnulus z ha (ha.trans_lt hab)]
  exact volume_roundAnnulus_pos hd z ha hab

private theorem newres_volume_eAnnulus_lt_top (z : Vec d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : volume (eAnnulus z a b) < ∞ := by
  rw [newres_eAnnulus_eq_roundAnnulus z ha (ha.trans_lt hab)]
  exact volume_roundAnnulus_lt_top z a (ha.trans hab.le)

private theorem newres_volume_eAnnulus_scale (z : Vec d) {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    volume (eAnnulus z (a * R) (b * R)) =
      ENNReal.ofReal (R ^ d) * volume (eAnnulus (0 : Vec d) a b) := by
  change volume (Neumann.roundAnnulus z (a * R) (b * R)) =
    ENNReal.ofReal (R ^ d) * volume (Neumann.roundAnnulus (0 : Vec d) a b)
  rw [mul_comm a R, mul_comm b R, ← Neumann.translate_roundAnnulus,
    ← Neumann.smul_roundAnnulus_zero hR, volume_translateSet_eq, volume_smul_set_of_nonneg hR.le]

private theorem newres_vecLpNorm_eq_mul_avgLpNorm {U : Set (Vec d)}
    (hU : 0 < volume U) (hU' : volume U < ∞) (p : ℝ≥0∞) (F : Vec d → Vec d) :
    vecLpNorm p U F = volume U ^ (1 / p).toReal * vecAvgLpNorm p U F := by
  rw [vecAvgLpNorm, PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hU'.ne, ← mul_assoc,
    ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
    ENNReal.mul_inv_cancel hU.ne' hU'.ne, ENNReal.one_rpow, one_mul, vecLpNorm]

/-- The annular comparison used to sum unnormalized `(4d)`-th powers (Section 11),
with the `(4d)`-norm on both annuli. The constant is chosen before the radii and the fields. -/
theorem newres_clearAnnulus_lp_conversion (hd : 0 < d) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      ∀ (w F : Vec d → Vec d) (A : ℝ≥0∞),
      vecAvgLpNorm (4 * d : ℕ) (clearAplus z R) w ≤
        A * vecAvgLpNorm (4 * d : ℕ) (clearA z R) F →
      vecLpNorm (4 * d : ℕ) (clearAplus z R) w ≤
        (C * A) * vecLpNorm (4 * d : ℕ) (clearA z R) F := by
  let V := volume (clearA (0 : Vec d) 1)
  let Vp := volume (clearAplus (0 : Vec d) 1)
  let p : ℝ≥0∞ := (4 * d : ℕ)
  let a : ℝ := (1 / p).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hV : 0 < V := by
    dsimp [V, clearA]
    exact newres_volume_eAnnulus_pos hd _ (by norm_num) (by norm_num)
  have hVt : V < ∞ := by
    dsimp [V, clearA]
    exact newres_volume_eAnnulus_lt_top _ (by norm_num) (by norm_num)
  have hVpt : Vp < ∞ := by
    dsimp [Vp, clearAplus]
    exact newres_volume_eAnnulus_lt_top _ (by norm_num) (by norm_num)
  let C := (Vp * V⁻¹) ^ a
  refine ⟨C, (ENNReal.rpow_ne_top_of_nonneg ha
    (ENNReal.mul_ne_top hVpt.ne (ENNReal.inv_ne_top.mpr hV.ne'))).lt_top, ?_⟩
  intro z R hR w F A h
  have hAt : volume (clearA z R) < ∞ := newres_volume_eAnnulus_lt_top _
    (by positivity) (by linarith only [hR])
  have hApt : volume (clearAplus z R) < ∞ := newres_volume_eAnnulus_lt_top _
    (by positivity) (by linarith only [hR])
  have hA : 0 < volume (clearA z R) := newres_volume_eAnnulus_pos hd _
    (by positivity) (by linarith only [hR])
  have hAp : 0 < volume (clearAplus z R) := newres_volume_eAnnulus_pos hd _
    (by positivity) (by linarith only [hR])
  have hscale : volume (clearAplus z R) = (Vp * V⁻¹) * volume (clearA z R) := by
    change volume (eAnnulus z (1.08 * R) (1.62 * R)) =
      _ * volume (eAnnulus z (1.10 * R) (1.60 * R))
    rw [newres_volume_eAnnulus_scale z hR 1.08 1.62, newres_volume_eAnnulus_scale z hR 1.10 1.60]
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
  rw [newres_vecLpNorm_eq_mul_avgLpNorm hAp hApt, newres_vecLpNorm_eq_mul_avgLpNorm hA hAt]
  calc
    _ ≤ volume (clearAplus z R) ^ a *
        (A * vecAvgLpNorm p (clearA z R) F) := mul_le_mul_right h _
    _ = _ := by
      rw [hscale, ENNReal.mul_rpow_of_nonneg _ _ ha]
      change C * volume (clearA z R) ^ a * (A * vecAvgLpNorm p (clearA z R) F) =
        (C * A) * (volume (clearA z R) ^ a * vecAvgLpNorm p (clearA z R) F)
      ac_rfl

/-- The `(2d)`-norm of the annulus is at most its `(4d)`-norm. -/
theorem newres_vecAvgLpNorm_two_le_four (hd : 0 < d) (z : Vec d) {R : ℝ} (hR : 0 < R)
    (F : Vec d → Vec d) :
    vecAvgLpNorm (2 * d : ℕ) (clearA z R) F ≤ vecAvgLpNorm (4 * d : ℕ) (clearA z R) F := by
  refine PoincareForms.avgLpNorm_mono_exponent ?_ ?_ ?_ _
  · exact_mod_cast (show 2 * d ≤ 4 * d by omega)
  · exact newres_volume_eAnnulus_pos hd _ (by positivity) (by linarith only [hR])
  · exact newres_volume_eAnnulus_lt_top _ (by positivity) (by linarith only [hR])

private theorem newres_vecDot_sub_right (a u v : Vec d) :
    vecDot a u - vecDot a v = vecDot a (u - v) := by
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- **The datum of the lift of a difference** (Section 11): with `|∇λ_i| ≤ 5/R` on `A`,
`‖1_{K^c} |∇λ_i · (q₁ - q₂)|‖_{L̲^{2d}(A)} ≤ (5/R) ‖1_{K^c}(q₁ - q₂)‖_{L̲^{2d}(A)}`. -/
theorem newres_datum_avg_le {K : Set (Vec d)} (hK : MeasurableSet K) {xs : Vec d} {R : ℝ}
    (hR : 0 < R) {dl q₁ q₂ : Vec d → Vec d}
    (hg : AEStronglyMeasurable (fun x => vecDot (dl x) (q₁ x) - vecDot (dl x) (q₂ x))
      (volume.restrict (clearA xs R \ K)))
    (hgrad : ∀ᵐ x ∂volume.restrict (clearA xs R), vecEuclideanNorm (dl x) ≤ 5 / R) :
    avgLpNorm (2 * d : ℕ) (clearA xs R)
        (Kᶜ.indicator fun x => |vecDot (dl x) (q₁ x) - vecDot (dl x) (q₂ x)|) ≤
      ENNReal.ofReal (5 / R) * vecAvgLpNorm (2 * d : ℕ) (clearA xs R)
        (vecIndicator Kᶜ (fun x => q₁ x - q₂ x)) := by
  let A := clearA xs R
  let μ := (volume A)⁻¹ • volume.restrict A
  have h5 : 0 ≤ 5 / R := by positivity
  have hraw : AEStronglyMeasurable (Kᶜ.indicator fun x =>
      |vecDot (dl x) (q₁ x) - vecDot (dl x) (q₂ x)|) (volume.restrict A) := by
    apply (aestronglyMeasurable_indicator_iff hK.compl).mpr
    rw [Measure.restrict_restrict hK.compl, inter_comm, ← Set.sdiff_eq]
    exact continuous_abs.comp_aestronglyMeasurable hg
  have hm := hraw.mono_ac (Measure.smul_absolutelyContinuous (c := (volume A)⁻¹))
  have hgrad' : ∀ᵐ x ∂μ, vecEuclideanNorm (dl x) ≤ 5 / R :=
    hgrad.filter_mono (Measure.ae_mono' Measure.smul_absolutelyContinuous)
  let F (x : Vec d) := vecEuclideanNorm (vecIndicator Kᶜ (fun x => q₁ x - q₂ x) x)
  change eLpNorm _ _ μ ≤ ENNReal.ofReal (5 / R) * eLpNorm F _ μ
  rw [← abs_of_nonneg h5, ← Real.enorm_eq_ofReal_abs, ← eLpNorm_const_smul]
  refine eLpNorm_mono_ae_real hm ?_
  filter_upwards [hgrad'] with x hx
  rw [Real.norm_eq_abs]
  by_cases hxK : x ∈ Kᶜ
  · rw [indicator_of_mem hxK, abs_abs]
    have hq : vecIndicator Kᶜ (fun x => q₁ x - q₂ x) x = q₁ x - q₂ x := by
      simp only [vecIndicator, hxK, ite_true]
    change |vecDot (dl x) (q₁ x) - vecDot (dl x) (q₂ x)| ≤ (5 / R) * F x
    rw [show F x = vecEuclideanNorm (q₁ x - q₂ x) by dsimp only [F]; rw [hq],
      newres_vecDot_sub_right]
    exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right hx (vecEuclideanNorm_nonneg _))
  · rw [indicator_of_notMem hxK, abs_zero]
    change 0 ≤ (5 / R) * F x
    exact mul_nonneg h5 (vecEuclideanNorm_nonneg _)

end IsotropicDrift.Construction

end
