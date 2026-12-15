/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Disjoint summation of annular currents

The annuli of one generation are disjoint in the (2d)-power summation
at Section 11.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem vecLpNorm_rpow {p : ℝ} (hp : 0 < p) (U : Set (Vec d))
    (F : Vec d → Vec d)
    (hF : AEStronglyMeasurable (fun x => vecEuclideanNorm (F x)) (volume.restrict U)) :
    vecLpNorm (ENNReal.ofReal p) U F ^ p =
      ∫⁻ x in U, ENNReal.ofReal (vecEuclideanNorm (F x)) ^ p := by
  rw [vecLpNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hF, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]

/-- Summing the (p)-th powers of disjointly supported lifts, as in
Section 11. The domains controlling the individual input norms
are also disjoint and contained in the common input domain. -/
theorem vecLpNorm_sum_disjoint_le {ι : Type*} {s : Finset ι} {p : ℝ} (hp : 0 < p)
    {A Ap : ι → Set (Vec d)} {U : Set (Vec d)} {F : Vec d → Vec d}
    {w : ι → Vec d → Vec d} {C : ℝ≥0∞}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hAp : ∀ i ∈ s, MeasurableSet (Ap i))
    (hDisjA : (↑s : Set ι).PairwiseDisjoint A)
    (hDisjAp : (↑s : Set ι).PairwiseDisjoint Ap)
    (hSub : ∀ i ∈ s, A i ⊆ U)
    (hF : AEStronglyMeasurable F (volume.restrict U))
    (hw : ∀ i ∈ s, AEStronglyMeasurable (w i) volume)
    (hSupp : ∀ i ∈ s, ∀ᵐ x ∂volume, x ∉ Ap i → w i x = 0)
    (hLp : ∀ i ∈ s, vecLpNorm (ENNReal.ofReal p) (Ap i) (w i) ≤
      C * vecLpNorm (ENNReal.ofReal p) (A i) F) :
    vecLpNorm (ENNReal.ofReal p) univ (fun x => ∑ i ∈ s, w i x) ≤
      C * vecLpNorm (ENNReal.ofReal p) U F := by
  classical
  let g (x : Vec d) := ENNReal.ofReal (vecEuclideanNorm (∑ i ∈ s, w i x)) ^ p
  let bigAp := ⋃ i ∈ s, Ap i
  have hSupp' : ∀ᵐ x ∂volume, ∀ i ∈ s, x ∉ Ap i → w i x = 0 := by
    change ∀ᵐ x ∂volume, ∀ i ∈ (↑s : Set ι), x ∉ Ap i → w i x = 0
    exact (ae_ball_iff (Finset.finite_toSet s).countable).mpr hSupp
  have hzero : ENNReal.ofReal (vecEuclideanNorm (0 : Vec d)) ^ p = 0 := by
    rw [vecEuclideanNorm_eq_zero_iff.mpr rfl, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp]
  have hlocal (i : ι) (hi : i ∈ s) :
      (∫⁻ x in Ap i, g x) = vecLpNorm (ENNReal.ofReal p) (Ap i) (w i) ^ p := by
    rw [vecLpNorm_rpow hp _ _
      (continuous_vecEuclideanNorm.comp_aestronglyMeasurable (hw i hi).restrict)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hAp i hi), hSupp'.filter_mono
      (ae_mono Measure.restrict_le_self)] with x hx hsupp
    dsimp only [g]
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      exact hsupp j hj (fun hxj => Set.disjoint_left.mp (hDisjAp hj hi hji) hxj hx)
    · exact fun hn => (hn hi).elim
  have hmeas : MeasurableSet bigAp := MeasurableSet.biUnion s.countable_toSet hAp
  have hglobal : (∫⁻ x, g x) = ∫⁻ x in bigAp, g x := by
    rw [← lintegral_indicator hmeas]
    refine lintegral_congr_ae (hSupp'.mono fun x hsupp => ?_)
    by_cases hx : x ∈ bigAp
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      dsimp only [g]
      rw [Finset.sum_eq_zero (fun i hi => hsupp i hi (fun hx' =>
        hx (mem_iUnion₂.mpr ⟨i, hi, hx'⟩))), hzero]
  have hsource : (∑ i ∈ s, vecLpNorm (ENNReal.ofReal p) (A i) F ^ p) ≤
      vecLpNorm (ENNReal.ofReal p) U F ^ p := by
    have hmag := continuous_vecEuclideanNorm.comp_aestronglyMeasurable hF
    rw [vecLpNorm_rpow hp _ _ hmag]
    calc
      _ = ∑ i ∈ s, ∫⁻ x in A i, ENNReal.ofReal (vecEuclideanNorm (F x)) ^ p := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact vecLpNorm_rpow hp _ _ (hmag.mono_measure (Measure.restrict_mono (hSub i hi) le_rfl))
      _ = ∫⁻ x in ⋃ i ∈ s, A i, ENNReal.ofReal (vecEuclideanNorm (F x)) ^ p :=
        (lintegral_biUnion_finset hDisjA hA _).symm
      _ ≤ _ := lintegral_mono_set (iUnion₂_subset hSub)
  apply (ENNReal.rpow_le_rpow_iff hp).mp
  have hsum : AEStronglyMeasurable (fun x => ∑ i ∈ s, w i x) volume := by
    rw [show (fun x => ∑ i ∈ s, w i x) = ∑ i ∈ s, w i from
      funext fun x => (Finset.sum_apply x s w).symm]
    exact Finset.aestronglyMeasurable_sum s hw
  rw [vecLpNorm_rpow hp _ _ (by simpa only [Measure.restrict_univ] using
    continuous_vecEuclideanNorm.comp_aestronglyMeasurable hsum),
    Measure.restrict_univ, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  change (∫⁻ x, g x) ≤ _
  calc
    _ = ∑ i ∈ s, vecLpNorm (ENNReal.ofReal p) (Ap i) (w i) ^ p := by
      rw [hglobal, lintegral_biUnion_finset hDisjAp hAp]
      exact Finset.sum_congr rfl hlocal
    _ ≤ ∑ i ∈ s, C ^ p * vecLpNorm (ENNReal.ofReal p) (A i) F ^ p := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      exact ENNReal.rpow_le_rpow (hLp i hi) hp.le
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_right hsource _

end IsotropicDrift.Construction

end
