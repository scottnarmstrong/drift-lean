/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.LogBands
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Removing the enlargement of a finite interval union

The measure of the enlarged union increases by at most two endpoint
intervals of length ε for each original interval.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Truncation

/-- The measure excess of the enlarged bands is at most twice the enlargement
times the number of bands, including when original bands overlap. -/
theorem toReal_volume_bandUnion_le {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (volume (bandUnion a b ε)).toReal ≤
      (volume (bandUnion a b 0)).toReal + 2 * Fintype.card ι * ε := by
  let ends : ι → Set ℝ := fun i => Icc (a i - ε) (a i) ∪ Icc (b i) (b i + ε)
  have hsub : bandUnion a b ε ⊆ bandUnion a b 0 ∪ ⋃ i, ends i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    by_cases ha : x < a i
    · exact Or.inr (mem_iUnion.mpr ⟨i, Or.inl ⟨hi.1, ha.le⟩⟩)
    by_cases hb : b i < x
    · exact Or.inr (mem_iUnion.mpr ⟨i, Or.inr ⟨hb.le, hi.2⟩⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨i, by simpa only [sub_zero, add_zero] using
        (show x ∈ Icc (a i) (b i) from ⟨le_of_not_gt ha, le_of_not_gt hb⟩)⟩)
  have hends (i : ι) : volume (ends i) ≤ ENNReal.ofReal (2 * ε) := by
    refine (measure_union_le _ _).trans_eq ?_
    rw [Real.volume_Icc, Real.volume_Icc, show a i - (a i - ε) = ε by ring,
      show b i + ε - b i = ε by ring, ← ENNReal.ofReal_add hε hε, two_mul]
  have hs : volume (⋃ i, ends i) ≤ ENNReal.ofReal (2 * Fintype.card ι * ε) := by
    calc
      _ ≤ ∑' i, volume (ends i) := measure_iUnion_le ends
      _ ≤ ∑' _ : ι, ENNReal.ofReal (2 * ε) := ENNReal.tsum_le_tsum hends
      _ = ENNReal.ofReal (2 * Fintype.card ι * ε) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring
  have hv : volume (bandUnion a b ε) ≤
      volume (bandUnion a b 0) + ENNReal.ofReal (2 * Fintype.card ι * ε) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right hs _))
  have hfin := (isCompact_bandUnion (a := a) (b := b) (ε := 0)).measure_lt_top (μ := volume) |>.ne
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) hv
  rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h

/-- A uniform bound obtained with all positive enlargements passes to the
unenlarged interval union. -/
theorem le_toReal_volume_bandUnion_of_forall_pos {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    {x K : ℝ} (h : ∀ ε > 0, x ≤ (volume (bandUnion a b ε)).toReal + K) :
    x ≤ (volume (bandUnion a b 0)).toReal + K := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let N : ℝ := 2 * Fintype.card ι
  let ε := δ / (N + 1)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hden : 0 < N + 1 := by linarith only [hN]
  have hε : 0 < ε := div_pos hδ hden
  have hsmall : N * ε ≤ δ := by
    dsimp only [ε]
    rw [← mul_div_assoc, div_le_iff₀ hden]
    linarith only [hδ]
  have hbound := toReal_volume_bandUnion_le a b hε.le
  exact (h ε hε).trans (by linarith only [hbound, hsmall, show N = 2 * Fintype.card ι from rfl])

end IsotropicDrift.Foundations.Truncation
