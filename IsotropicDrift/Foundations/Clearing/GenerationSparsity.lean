/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.EuclideanBall
import PDEFoundation.Measure.BallVolume
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Restrict

/-! # Major subsets of the doubles in the removal argument -/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE

variable {d : ℕ}

/-- Section 8. The union of the lower generations
occupies at most the stated fraction of a processed double. The complements
are pairwise disjoint major subsets. The normalized norm of the lower-union
indicator supplies the small factor in the weighted maximal inequality. -/
theorem removal_major_subsets {ι : Type*} [Fintype ι]
    (p : ι → Vec d) (ρ : ι → ℝ) (j : ι → ℕ) (v : ℕ → ℝ≥0∞) (vStar : ℝ≥0∞)
    (hρ : ∀ i, 0 < ρ i) (hv : ∑' k, v k ≤ vStar) (hvStar : vStar ≤ 1 / 2)
    (b : ℝ) (hb : 0 < b) :
    let B i := euclideanBall (p i) (2 * ρ i)
    let U k := ⋃ i : {i // j i = k}, B i.val
    let L i := ⋃ k : {k // k < j i}, U k.val
    let E i := B i \ L i
    (∀ i l, i ≠ l → j i = j l → Disjoint (B i) (B l)) →
    (∀ i k, k < j i → volume (B i ∩ U k) ≤ v k * volume (B i)) →
    (∀ i, MeasurableSet (E i) ∧ E i ⊆ B i ∧ volume (B i) ≤ 2 * volume (E i)) ∧
      Pairwise (fun i l => Disjoint (E i) (E l)) ∧
      ∀ i, avgLpNorm (ENNReal.ofReal b) (B i) ((L i).indicator (fun _ => (1 : ℝ))) ≤
        vStar ^ (1 / b) := by
  classical
  dsimp only
  let B i := euclideanBall (p i) (2 * ρ i)
  let U k := ⋃ i : {i // j i = k}, B i.val
  let L i := ⋃ k : {k // k < j i}, U k.val
  let E i := B i \ L i
  change (∀ i l, i ≠ l → j i = j l → Disjoint (B i) (B l)) →
    (∀ i k, k < j i → volume (B i ∩ U k) ≤ v k * volume (B i)) → _
  intro hsame hvol
  have hBm (i : ι) : MeasurableSet (B i) := (isOpen_euclideanBall _ _).measurableSet
  have hUm (k : ℕ) : MeasurableSet (U k) := MeasurableSet.iUnion fun i => hBm i
  have hLm (i : ι) : MeasurableSet (L i) :=
    MeasurableSet.iUnion fun k => hUm k
  have hmem (i : ι) : B i ⊆ U (j i) := subset_iUnion (fun l : {l // j l = j i} => B l) ⟨i, rfl⟩
  have hsmall (i : ι) : volume (B i ∩ L i) ≤ vStar * volume (B i) := by
    calc
      _ = volume (⋃ k : {k // k < j i}, B i ∩ U k.val) := by rw [← inter_iUnion]
      _ ≤ ∑' k : {k // k < j i}, volume (B i ∩ U k.val) := measure_iUnion_le _
      _ ≤ ∑' k : {k // k < j i}, v k.val * volume (B i) :=
        ENNReal.tsum_le_tsum fun k => hvol i k k.property
      _ = (∑' k : {k // k < j i}, v k.val) * volume (B i) := ENNReal.tsum_mul_right
      _ ≤ _ := mul_le_mul_left (le_trans (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective v) hv) _
  refine ⟨fun i => ⟨(hBm i).diff (hLm i), sdiff_subset, ?_⟩, ?_, ?_⟩
  · have htop : volume (B i) ≠ ∞ := volume_euclideanBall_ne_top _ (mul_nonneg (by norm_num) (hρ i).le)
    have hEtop : volume (E i) ≠ ∞ := ne_top_of_le_ne_top htop (measure_mono sdiff_subset)
    have hItop : volume (B i ∩ L i) ≠ ∞ := ne_top_of_le_ne_top htop (measure_mono inter_subset_left)
    have hsplit : volume (E i) + volume (B i ∩ L i) = volume (B i) :=
      measure_sdiff_add_inter (B i) (hLm i)
    have hsmall' : volume (B i ∩ L i) ≤ (1 / 2) * volume (B i) :=
      (hsmall i).trans (mul_le_mul_left hvStar _)
    have hsplit' := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add hEtop hItop] at hsplit'
    have hsmall'' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞) htop) hsmall'
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat] at hsmall''
    apply (ENNReal.toReal_le_toReal htop (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hEtop)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    linarith only [hsplit', hsmall'']
  · intro i l hneq
    rcases lt_trichotomy (j i) (j l) with hlt | he | hgt
    · refine disjoint_left.2 fun x hx hx' => hx'.2 ?_
      exact mem_iUnion.2 ⟨⟨j i, hlt⟩, hmem i hx.1⟩
    · exact (hsame i l hneq he).mono sdiff_subset sdiff_subset
    · refine disjoint_left.2 fun x hx hx' => hx.2 ?_
      exact mem_iUnion.2 ⟨⟨j l, hgt⟩, hmem l hx'.1⟩
  · intro i
    let μ := (volume (B i))⁻¹ • volume.restrict (B i)
    have hprob : μ (L i) ≤ vStar := by
      have hr : 0 < 2 * ρ i := mul_pos (by norm_num) (hρ i)
      have hpos := (volume_euclideanBall_pos (p i) hr).ne'
      have htop := volume_euclideanBall_ne_top (p i) hr.le
      change ((volume (B i))⁻¹ • volume.restrict (B i)) (L i) ≤ vStar
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hLm i), inter_comm]
      calc
        _ ≤ (volume (B i))⁻¹ * (vStar * volume (B i)) := mul_le_mul_right (hsmall i) _
        _ = _ := by rw [mul_left_comm, ENNReal.inv_mul_cancel hpos htop, mul_one]
    change eLpNorm ((L i).indicator (fun _ => (1 : ℝ))) (ENNReal.ofReal b) μ ≤ _
    rw [eLpNorm_indicator_const (hLm i).nullMeasurableSet (ENNReal.ofReal_pos.mpr hb).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb.le]
    simpa only [enorm_one, one_mul] using ENNReal.rpow_le_rpow hprob (one_div_nonneg.mpr hb.le)

end IsotropicDrift.Foundations.Clearing
