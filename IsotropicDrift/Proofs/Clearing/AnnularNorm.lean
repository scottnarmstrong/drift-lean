/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Proofs.Clearing.AnnularPadding
import IsotropicDrift.Foundations.Poincare.RoundAnnulus
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Scaling.Affine
import Mathlib.Tactic.Positivity

/-! # Volume normalization of the annular clearing estimate (Section 8) -/

public section

open PDE MeasureTheory Set IsotropicDrift.Foundations
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem annulus_affine (x : Vec d) {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    eAnnulus x (a * R) (b * R) = Scaling.affineDomain x R (eAnnulus 0 a b) := by
  ext y
  rw [Scaling.mem_affineDomain_iff hR.ne']
  change (a * R < vecEuclideanNorm (y - x) ∧ vecEuclideanNorm (y - x) < b * R) ↔
    (a < vecEuclideanNorm (R⁻¹ • (y - x) - 0) ∧ vecEuclideanNorm (R⁻¹ • (y - x) - 0) < b)
  rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul,
    lt_div_iff₀ hR, div_lt_iff₀ hR]

private theorem volume_annulus_unit_pos_finite (hd : 0 < d) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    0 < volume (eAnnulus (0 : Vec d) a b) ∧ volume (eAnnulus (0 : Vec d) a b) < ∞ := by
  have he : eAnnulus (0 : Vec d) a b = roundAnnulus 0 a b := by
    ext y
    exact (mem_roundAnnulus ha (ha.trans_lt hab)).symm
  rw [he]
  exact ⟨volume_roundAnnulus_pos hd _ ha hab, volume_roundAnnulus_lt_top _ _ (ha.trans hab.le)⟩

private theorem scale_power {R : ℝ} (hR : 0 < R) {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (R ^ d) ^ p = ENNReal.ofReal R ^ ((d : ℝ) * p) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hR.le _) hp,
    ENNReal.ofReal_rpow_of_nonneg hR.le (mul_nonneg (Nat.cast_nonneg _) hp),
    ← Real.rpow_natCast, Real.rpow_mul hR.le]

/-- Passing from ordinary norms to the two normalized annular norms changes
the factor (R^{3/4}) into (R), with a dimensional multiplicative constant. -/
theorem exists_clearing_annular_normalization (hd : 3 ≤ d) {C : ℝ≥0∞} (hC : C < ∞) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (x : Vec d) (R : ℝ), 0 < R →
      ∀ (K : Set (Vec d)), MeasurableSet K → ∀ (g : Vec d → ℝ) (G : Vec d → Vec d),
        AEStronglyMeasurable g (volume.restrict (clearA x R \ K)) →
        eLpNorm (fun y => vecEuclideanNorm (G y)) (4 * d : ℕ) volume ≤
          C * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) *
            eLpNorm ((clearA x R \ K).indicator g) (2 * d : ℕ) volume →
        vecAvgLpNorm (4 * d : ℕ) (clearAplus x R) G ≤
          ENNReal.ofReal (C' * R) *
            avgLpNorm (2 * d : ℕ) (clearA x R) (Kᶜ.indicator fun y => |g y|) := by
  let V := volume (clearA (0 : Vec d) 1)
  let W := volume (clearAplus (0 : Vec d) 1)
  have hV : 0 < V ∧ V < ∞ := by
    simpa [V, clearA] using volume_annulus_unit_pos_finite (by omega : 0 < d)
      (by norm_num : (0 : ℝ) ≤ 1.10) (by norm_num : (1.10 : ℝ) < 1.60)
  have hW : 0 < W ∧ W < ∞ := by
    simpa [W, clearAplus] using volume_annulus_unit_pos_finite (by omega : 0 < d)
      (by norm_num : (0 : ℝ) ≤ 1.08) (by norm_num : (1.08 : ℝ) < 1.62)
  let a := 1 / (2 * (d : ℝ))
  let b := 1 / (4 * (d : ℝ))
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let D := C * V ^ a * W⁻¹ ^ b
  have hD : D < ∞ := by
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC
      (ENNReal.rpow_ne_top_of_nonneg ha hV.2.ne).lt_top)
      (ENNReal.rpow_ne_top_of_nonneg hb (ENNReal.inv_ne_top.mpr hW.1.ne')).lt_top
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro x R hR K hK g G hgm hBound
  let A := clearA x R
  let Ap := clearAplus x R
  let F : Vec d → ℝ := Kᶜ.indicator fun y => |g y|
  let J := ENNReal.ofReal (R ^ d)
  have hJ : 0 < J ∧ J < ∞ := ⟨ENNReal.ofReal_pos.mpr (pow_pos hR _), ENNReal.ofReal_lt_top⟩
  have hAV : volume A = J * V := by
    rw [show A = Scaling.affineDomain x R (clearA 0 1) by
      simpa only [A, clearA, mul_one] using annulus_affine x hR 1.10 1.60,
      Scaling.volume_affineDomain _ hR]
  have hApV : volume Ap = J * W := by
    rw [show Ap = Scaling.affineDomain x R (clearAplus 0 1) by
      simpa only [Ap, clearAplus, mul_one] using annulus_affine x hR 1.08 1.62,
      Scaling.volume_affineDomain _ hR]
  have hA₁ : 0 < volume A := hAV ▸ pos_iff_ne_zero.mpr (mul_ne_zero hJ.1.ne' hV.1.ne')
  have hA₂ : volume A < ∞ := hAV ▸ ENNReal.mul_lt_top hJ.2 hV.2
  have hAp₂ : volume Ap < ∞ := hApV ▸ ENNReal.mul_lt_top hJ.2 hW.2
  have hAm : MeasurableSet A := (isOpen_eAnnulus _ _ _).measurableSet
  have hOrd :
      eLpNorm ((A \ K).indicator g) (2 * d : ℕ) volume =
        eLpNorm F (2 * d : ℕ) (volume.restrict A) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hAm.diff hK)]
    change _ = eLpNorm (Kᶜ.indicator fun y => |g y|) _ _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.compl, Measure.restrict_restrict hK.compl]
    rw [inter_comm, ← sdiff_eq]
    simpa only [A, Real.norm_eq_abs] using (eLpNorm_norm (p := (2 * d : ℕ)) g hgm).symm
  have ha' : (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal = a := by
    simp [a, Nat.cast_mul]
  have hb' : (1 / ((4 * d : ℕ) : ℝ≥0∞)).toReal = b := by
    simp [b, Nat.cast_mul]
  have hAinv :
      eLpNorm F (2 * d : ℕ) (volume.restrict A) =
        volume A ^ a * avgLpNorm (2 * d : ℕ) A F := by
    rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hA₂.ne, ha', ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_inv_cancel hA₁.ne' hA₂.ne,
      ENNReal.one_rpow, one_mul]
  have hPow :
      (volume Ap)⁻¹ ^ b * (C * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) * volume A ^ a) =
        D * ENNReal.ofReal R := by
    have haD : (d : ℝ) * a = 1 / 2 := by dsimp [a]; field_simp
    have hbD : (d : ℝ) * b = 1 / 4 := by dsimp [b]; field_simp
    let r := ENNReal.ofReal R
    have hr := ENNReal.ofReal_pos.mpr hR
    rw [hApV, hAV, ENNReal.inv_rpow, ENNReal.mul_rpow_of_nonneg _ _ hb,
      ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_inv
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg hb hW.2.ne))
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg hb hJ.2.ne)),
      scale_power hR hb, scale_power hR ha, haD, hbD, ← ENNReal.rpow_neg,
      ← ENNReal.inv_rpow, ← ENNReal.ofReal_rpow_of_nonneg hR.le (by norm_num)]
    calc
      _ = D * ((r ^ (-(1 / 4) : ℝ) * r ^ (3 / 4 : ℝ)) * r ^ (1 / 2 : ℝ)) := by
        dsimp only [D, r]
        ac_rfl
      _ = D * r := by
        rw [← ENNReal.rpow_add _ _ hr.ne' ENNReal.ofReal_ne_top,
          ← ENNReal.rpow_add _ _ hr.ne' ENNReal.ofReal_ne_top]
        norm_num [r]
  have hFinal : D * ENNReal.ofReal R ≤ ENNReal.ofReal ((D.toReal + 1) * R) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    have hDC : D ≤ ENNReal.ofReal (D.toReal + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hD.ne]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    exact mul_le_mul' hDC le_rfl
  change vecAvgLpNorm _ Ap G ≤ ENNReal.ofReal _ * avgLpNorm _ A F
  rw [vecAvgLpNorm, PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hAp₂.ne, hb']
  have hh := (eLpNorm_mono_measure (fun y => vecEuclideanNorm (G y)) (Measure.restrict_le_self (s := Ap))).trans hBound
  change _ ≤ C * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) * eLpNorm ((A \ K).indicator g) _ _ at hh
  rw [hOrd, hAinv, ← mul_assoc] at hh
  have hh' := mul_le_mul' (le_refl ((volume Ap)⁻¹ ^ b)) hh
  rw [← mul_assoc, hPow] at hh'
  exact hh'.trans (mul_le_mul' hFinal le_rfl)

end IsotropicDrift.Construction
