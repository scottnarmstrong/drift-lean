/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.Weight
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The measure estimate in weighted Sobolev

The Hölder and ellipticity-factor cancellation in Section 9 of an earlier version.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

private theorem norm_add_measure_le_max {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f (μ + ν))
    {q : ℝ} (hq : 0 < q) :
    eLpNorm f (ENNReal.ofReal q) (μ + ν) ≤
      (2 : ℝ≥0∞) ^ q⁻¹ * max (eLpNorm f (ENNReal.ofReal q) μ) (eLpNorm f (ENNReal.ofReal q) ν) := by
  have hq₀ := (ENNReal.ofReal_pos.mpr hq).ne'
  have hμ := hf.mono_measure (Measure.le_add_right le_rfl)
  have hν := hf.mono_measure (Measure.le_add_left le_rfl)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq₀ ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq₀ ENNReal.ofReal_ne_top hμ,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq₀ ENNReal.ofReal_ne_top hν, ENNReal.toReal_ofReal hq.le,
    lintegral_add_measure, one_div]
  let a := ∫⁻ x, ‖f x‖ₑ ^ q ∂μ
  let b := ∫⁻ x, ‖f x‖ₑ ^ q ∂ν
  change (a + b) ^ q⁻¹ ≤ (2 : ℝ≥0∞) ^ q⁻¹ * max (a ^ q⁻¹) (b ^ q⁻¹)
  have hsum : a + b ≤ (2 : ℝ≥0∞) * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (ENNReal.rpow_le_rpow hsum (inv_nonneg.mpr hq.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq.le)]
  congr 1
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, max_eq_right (ENNReal.rpow_le_rpow hab (inv_nonneg.mpr hq.le))]
  · rw [max_eq_left hab, max_eq_left (ENNReal.rpow_le_rpow hab (inv_nonneg.mpr hq.le))]

/-- In Section 9 of an earlier version, the two critical norm estimates imply the
weighted subcritical norm estimate. The interior factor cancels the ellipticity cost. -/
theorem weighted_sobolev_norm_le {d : ℕ} (hd : 3 ≤ d) {U E : Set (Vec d)}
    (hE : MeasurableSet E) {lam : ℝ} (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U)) {A B : ℝ}
    (hA : eLpNorm f (ENNReal.ofReal (HarnackTools.sobolevTwoStar d)) (volume.restrict (U ∩ E)) ≤
      ENNReal.ofReal A)
    (hB : eLpNorm f (ENNReal.ofReal (HarnackTools.sobolevTwoStar d)) (volume.restrict U) ≤
      ENNReal.ofReal (B / Real.sqrt lam)) :
    eLpNorm f (ENNReal.ofReal (2 * harnackKappa d)) (weightedMeasure U E lam) ≤
      ((2 : ℝ≥0∞) ^ (2 * harnackKappa d)⁻¹ *
        (volume U) ^ (1 / (4 * (d : ℝ)))) * ENNReal.ofReal (max A B) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : 0 < harnackKappa d :=
    zero_lt_one.trans (harnackKappa_gt_one (by linarith only [hd']))
  let q := 2 * harnackKappa d
  let p := HarnackTools.sobolevTwoStar d
  have hq : 0 < q := mul_pos (by norm_num) hk
  have hp : 0 < p := by
    unfold p HarnackTools.sobolevTwoStar
    exact div_pos (by linarith only [hd']) (by linarith only [hd'])
  have hgap : 1 / q - 1 / p = 1 / (4 * (d : ℝ)) :=
    harnack_holder_gap (by linarith only [hd'])
  have he : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have hqp : q ≤ p := by
    apply (one_div_le_one_div hp hq).mp
    linarith only [hgap, he]
  let W := (volume U) ^ (1 / (4 * (d : ℝ)))
  have hb (S : Set (Vec d)) (hS : S ⊆ U) :
      eLpNorm f (ENNReal.ofReal q) (volume.restrict S) ≤
        eLpNorm f (ENNReal.ofReal p) (volume.restrict S) * W := by
    have hm := Measure.restrict_mono_set volume hS
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hqp)
      (hf.mono_measure hm)
    rw [ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp.le,
      hgap, Measure.restrict_apply_univ] at hh
    refine hh.trans ?_
    gcongr
    exact ENNReal.rpow_le_rpow (measure_mono hS) he
  rw [weightedMeasure_eq U hE]
  have hfm := hf.mono_measure (weightedMeasure_le_and_ge U hE hlam hlam₁ hd).2
  rw [weightedMeasure_eq U hE] at hfm
  refine (norm_add_measure_le_max hfm hq).trans ?_
  rw [mul_assoc]
  gcongr 1
  apply max_le
  · refine (hb (U ∩ E) inter_subset_left).trans ?_
    rw [mul_comm W]
    gcongr
    exact hA.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · rw [norm_two_kappa_weighted_interior f hlam hd]
    have hi : eLpNorm f (ENNReal.ofReal q) (volume.restrict (U ∩ Eᶜ)) ≤
        ENNReal.ofReal (B / Real.sqrt lam) * W :=
      (eLpNorm_mono_measure f (Measure.restrict_mono_set _ inter_subset_left)).trans
        ((hb U Subset.rfl).trans (by gcongr))
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt lam) * (ENNReal.ofReal (B / Real.sqrt lam) * W) :=
        by gcongr
      _ = ENNReal.ofReal B * W := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr hlam).ne']
      _ ≤ W * ENNReal.ofReal (max A B) := by
        rw [mul_comm W]
        gcongr
        exact le_max_right _ _

end IsotropicDrift.Foundations.HarnackCore

end
