/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Foundations.HarnackTools.Constants
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import IsotropicDrift.Foundations.Truncation.WeightedNorm
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import PDEFoundation.Measure.NormalizedLp
import PDEFoundation.Measure.LpPower
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The drift budgets on a local patch

Conversion of the normalized norms in Section 9 and the
Hölder bound used in the logarithmic test at Section 9.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools RoughDrift Truncation

private theorem driftExponent_eq_natCast (d : ℕ) :
    driftExponent d = ((2 * d : ℕ) : ℝ≥0∞) := by
  rw [driftExponent, ← ENNReal.ofReal_natCast]
  push_cast
  ring_nf

/-- The two normalized budgets of `t.harnack` give the raw bounds
for the dual drift magnitude on a smaller equation patch. -/
theorem exists_raw_drift_budgets {d : ℕ} {U₀ : Set (Vec d)}
    (hU₀ : MeasurableSet U₀) (hpos : 0 < volume U₀) (hfin : volume U₀ ≠ ⊤) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {U E : Set (Vec d)}, U ⊆ U₀ → MeasurableSet E →
      ∀ (A : Vec d → Mat d) (b : Vec d → Vec d),
      AEStronglyMeasurable (fun x => fluxMagnitude (A x) (b x)) (volume.restrict (U ∩ E)) →
      (∀ᵐ x ∂volume.restrict (U ∩ E), ∀ v : Vec d,
        1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v)) →
      ∀ N₁ N₂ : ℝ, 0 ≤ N₁ → 0 ≤ N₂ →
      avgLpNorm (2 * d : ℕ) U₀ (E.indicator fun x => vecEuclideanNorm (b x)) ≤ ENNReal.ofReal N₁ →
      avgLpNorm (2 * d : ℕ) U₀ ((U₀ \ E).indicator fun x => fluxMagnitude (A x) (b x)) ≤ ENNReal.ofReal N₂ →
      eLpNorm (fun x => fluxMagnitude (A x) (b x)) (driftExponent d) (volume.restrict (U ∩ E)) ≤
        ENNReal.ofReal (D * N₁) ∧
      eLpNorm (fun x => fluxMagnitude (A x) (b x)) (driftExponent d) (volume.restrict (U ∩ Eᶜ)) ≤
        ENNReal.ofReal (D * N₂) := by
  let p := driftExponent d
  let K := (volume U₀ ^ (1 / p).toReal).toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hKn : volume U₀ ^ (1 / p).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hfin
  let v := (Real.sqrt (1 / 2))⁻¹
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let D := max 1 (max (v * K) K)
  refine ⟨D, le_max_left _ _, ?_⟩
  intro U E hU hE A b hg hEll N₁ N₂ hN₁ hN₂ he hi
  have hraw (S : Set (Vec d)) (hS : MeasurableSet S) (f : Vec d → ℝ)
      {N : ℝ} (hN : avgLpNorm (2 * d : ℕ) U₀ (S.indicator f) ≤ ENNReal.ofReal N) :
      eLpNorm f p (volume.restrict (U₀ ∩ S)) ≤ ENNReal.ofReal (K * N) := by
    have hh := eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hpos hfin.lt_top p (S.indicator f)
    change eLpNorm (S.indicator f) p (volume.restrict U₀) =
      volume U₀ ^ (1 / p).toReal * avgLpNorm p U₀ (S.indicator f) at hh
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS, Measure.restrict_restrict hS, inter_comm S U₀] at hh
    rw [hh, ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal hKn]
    gcongr
    dsimp only [p]
    rwa [driftExponent_eq_natCast]
  have he' := hraw E hE _ he
  have hi' := hraw (U₀ \ E) (hU₀.diff hE) _ hi
  have hEI : (U ∩ Eᶜ) ⊆ U₀ ∩ (U₀ \ E) := fun _ hx => ⟨hU hx.1, hU hx.1, hx.2⟩
  constructor
  · let g := fun x => vecEuclideanNorm (b x)
    have hgb : eLpNorm (fun x => fluxMagnitude (A x) (b x)) p (volume.restrict (U ∩ E)) ≤
        eLpNorm (v • g) p (volume.restrict (U ∩ E)) := by
      apply eLpNorm_mono_ae hg
      filter_upwards [hEll] with x hx
      rw [Real.norm_of_nonneg (show 0 ≤ fluxMagnitude (A x) (b x) from Real.sqrt_nonneg _), Pi.smul_apply, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg hv (vecEuclideanNorm_nonneg _))]
      exact fluxMagnitude_le (by norm_num) hx (b x)
    refine hgb.trans ?_
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hv]
    have hgn := (eLpNorm_mono_measure g (Measure.restrict_mono_set _ (inter_subset_inter_left E hU))).trans he'
    calc
      _ ≤ ENNReal.ofReal v * ENNReal.ofReal (K * N₁) := by gcongr
      _ = ENNReal.ofReal ((v * K) * N₁) := by rw [← ENNReal.ofReal_mul hv, mul_assoc]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hN₁)
  · exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hEI)).trans (hi'.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hN₂)))

/-- Finite volume turns the two drift budgets into the (L²) bound used
in the logarithmic test in Section 9. -/
theorem drift_two_sq_le {d : ℕ} (hd : 3 ≤ d) {U E : Set (Vec d)}
    (hE : MeasurableSet E) (hU : volume U ≠ ⊤)
    {g : Vec d → ℝ} (hg : MemLp g (driftExponent d) (volume.restrict U))
    {bE bI : ℝ} (hbE : 0 ≤ bE) (hbI : 0 ≤ bI)
    (hBE : eLpNorm g (driftExponent d) (volume.restrict (U ∩ E)) ≤ ENNReal.ofReal bE)
    (hBI : eLpNorm g (driftExponent d) (volume.restrict (U ∩ Eᶜ)) ≤ ENNReal.ofReal bI) :
    let w := (volume U ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (driftExponent d).toReal)).toReal
    MemLp g 2 (volume.restrict U) ∧
      (eLpNorm g 2 (volume.restrict U)).toReal ^ 2 ≤ w ^ 2 * (bE + bI) ^ 2 := by
  intro w
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2 : ℝ≥0∞) ≤ driftExponent d := by
    rw [driftExponent, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hd'])
  have hq : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / (driftExponent d).toReal := by
    rw [sub_nonneg]
    have he : (2 : ℝ) ≤ (driftExponent d).toReal := by
      rw [← ENNReal.toReal_ofNat (n := 2)]
      exact ENNReal.toReal_mono (by unfold driftExponent; exact ENNReal.ofReal_ne_top) hp
    rw [ENNReal.toReal_ofNat]
    exact one_div_le_one_div_of_le (by norm_num) he
  let μ := volume.restrict U
  let νE := volume.restrict (U ∩ E)
  let νI := volume.restrict (U ∩ Eᶜ)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hU
  have hg₂ := hg.mono_exponent hp
  refine ⟨hg₂, ?_⟩
  have hn (S : Set (Vec d)) (hSU : S ⊆ U) {B : ℝ} (hB : 0 ≤ B)
      (hle : eLpNorm g (driftExponent d) (volume.restrict S) ≤ ENNReal.ofReal B) :
      (eLpNorm g 2 (volume.restrict S)).toReal ≤ B * w := by
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hg.mono_measure
      (Measure.restrict_mono_set _ hSU)).aestronglyMeasurable
    rw [Measure.restrict_apply_univ] at hh
    have hh' := hh.trans (mul_le_mul' hle (ENNReal.rpow_le_rpow (measure_mono hSU) hq))
    have hnt := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := B)) (ENNReal.rpow_ne_top_of_nonneg hq hU)
    have ht := ENNReal.toReal_mono hnt hh'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at ht
  have hE2 := pow_le_pow_left₀ ENNReal.toReal_nonneg (hn _ inter_subset_left hbE hBE) 2
  have hI2 := pow_le_pow_left₀ ENNReal.toReal_nonneg (hn _ inter_subset_left hbI hBI) 2
  have hμE : νE ≤ μ := Measure.restrict_mono_set _ inter_subset_left
  have hμI : νI ≤ μ := Measure.restrict_mono_set _ inter_subset_left
  have hsplit : νE + νI = μ := by
    dsimp only [νE, νI, μ]
    rw [inter_comm U E, inter_comm U Eᶜ, ← Measure.restrict_restrict hE,
      ← Measure.restrict_restrict hE.compl, Measure.restrict_add_restrict_compl hE]
  have heq := integral_add_measure (hg₂.mono_measure hμE).integrable_sq
    (hg₂.mono_measure hμI).integrable_sq
  rw [hsplit, ← PDE.toReal_eLpNorm_two_sq_eq_integral_sq hg₂,
    ← PDE.toReal_eLpNorm_two_sq_eq_integral_sq (hg₂.mono_measure hμE),
    ← PDE.toReal_eLpNorm_two_sq_eq_integral_sq (hg₂.mono_measure hμI)] at heq
  rw [heq]
  calc
    _ ≤ (bE * w) ^ 2 + (bI * w) ^ 2 := add_le_add hE2 hI2
    _ = w ^ 2 * (bE ^ 2 + bI ^ 2) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg w)
      have h := mul_nonneg hbE hbI
      linarith only [h]

end IsotropicDrift.Foundations.HarnackCore

end
