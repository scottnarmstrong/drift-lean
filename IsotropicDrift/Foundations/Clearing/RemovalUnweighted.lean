/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.EuclideanBall
import IsotropicDrift.Foundations.Clearing.Summability
import PDEFoundation.Measure.BallVolume
import PDEFoundation.Measure.NormalizedLp

/-! # Summing the absolute values of the final corrections -/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE

/-- Section 8. Specializing the weighted maximal estimate
to the constant multiplier one controls the sum of all corrections. -/
theorem removal_sum_norm_le {d : ℕ} {t q b a : ℝ}
    (ht : 1 < t) (hb : 1 < b) (ha : 1 ≤ a)
    (hqa : q.HolderTriple a (Real.conjExponent b)) (hat : a < Real.conjExponent t) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ {ι : Type} [Fintype ι] (p : ι → Vec d) (r : ι → ℝ) (E : ι → Set (Vec d))
      (h : ι → Vec d → ℝ),
      (∀ i, 0 < r i) → (∀ i, MeasurableSet (E i)) →
      (∀ i, E i ⊆ euclideanBall (p i) (r i)) → Pairwise (fun i j => Disjoint (E i) (E j)) →
      (∀ i, volume (euclideanBall (p i) (r i)) ≤ 2 * volume (E i)) →
      (∀ i, MemLp (h i) (ENNReal.ofReal q) (volume.restrict (euclideanBall (p i) (r i)))) →
      (∀ i, Function.support (h i) ⊆ euclideanBall (p i) (r i)) →
      eLpNorm (fun x => ∑ i, |h i x|) (ENNReal.ofReal t) volume ≤
        C * (∑ i, volume (euclideanBall (p i) (r i)) *
          avgLpNorm (ENNReal.ofReal q) (euclideanBall (p i) (r i)) (h i) ^ t) ^ (1 / t) := by
  obtain ⟨C, hC, hBound⟩ := sparseBall_weighted_sum (d := d) ht hb ha hqa hat
  refine ⟨C, hC, ?_⟩
  intro ι _ p r E h hr hEm hSub hDis hHalf hh hSupp
  let B i := euclideanBall (p i) (r i)
  have hBt (i : ι) : volume (B i) < ∞ := (volume_euclideanBall_ne_top _ (hr i).le).lt_top
  have hB₀ (i : ι) : 0 < volume (B i) := volume_euclideanBall_pos (p i) (hr i)
  have hOne (i : ι) : MemLp (fun _ : Vec d => (1 : ℝ)) (ENNReal.ofReal b)
      (volume.restrict (B i)) := by
    let _ : IsFiniteMeasure (volume.restrict (B i)) := isFiniteMeasure_restrict.mpr (hBt i).ne
    exact memLp_const _
  have hn (i : ι) :
      avgLpNorm (ENNReal.ofReal b) (B i) (fun _ => (1 : ℝ)) = 1 := by
    let μ := (volume (B i))⁻¹ • volume.restrict (B i)
    let _ : IsProbabilityMeasure μ :=
      isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (hB₀ i) (hBt i)
    change eLpNorm (fun _ : Vec d => (1 : ℝ)) (ENNReal.ofReal b) μ = 1
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hb)).ne' (IsProbabilityMeasure.ne_zero _)]
    simp only [enorm_one, measure_univ, ENNReal.one_rpow, mul_one]
  have hsup : (⨆ i, avgLpNorm (ENNReal.ofReal b) (B i) (fun _ => (1 : ℝ))) ≤ 1 :=
    iSup_le fun i => (hn i).le
  have hW := hBound p r E (fun _ _ => 1) h hr hEm hSub hDis hHalf
    (fun _ _ => zero_le_one) hOne hh hSupp
  simpa only [one_mul, mul_one] using hW.trans
    (mul_le_mul_left (mul_le_mul_right hsup C) _)

end IsotropicDrift.Foundations.Clearing
