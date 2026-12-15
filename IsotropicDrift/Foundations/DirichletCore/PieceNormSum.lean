/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Summing local Sobolev estimates on disjoint pieces

The paper, Section 15.
-/

public section

open Set Function MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.DirichletCore

private theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {p : ℝ} (hp : 1 ≤ p) : (∑ i ∈ s, f i ^ p) ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hp)

private theorem eLpNorm_rpow_iUnion {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i))
    (hDisj : Pairwise (Disjoint on D)) {f : X → ℝ} {p : ℝ≥0∞}
    (hp₀ : 0 < p.toReal) (hf : AEStronglyMeasurable f (μ.restrict (⋃ i, D i))) :
    eLpNorm f p (μ.restrict (⋃ i, D i)) ^ p.toReal =
      ∑ i, eLpNorm f p (μ.restrict (D i)) ^ p.toReal := by
  have hp := ENNReal.toReal_pos_iff.mp hp₀
  have he {V : Set X} (hV : V ⊆ ⋃ i, D i) :
      eLpNorm f p (μ.restrict V) ^ p.toReal = ∫⁻ x in V, ‖f x‖ₑ ^ p.toReal ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp.1.ne' hp.2.ne
      (hf.mono_measure (Measure.restrict_mono_set μ hV)), ← ENNReal.rpow_mul,
      one_div_mul_cancel hp₀.ne', ENNReal.rpow_one]
  rw [he Subset.rfl, lintegral_iUnion hD hDisj, tsum_fintype]
  simp only [he (subset_iUnion D _)]

/-- A common local estimate from L^q to L^p with q ≤ p sums on
disjoint pieces with the same constant. This is the use of q̄ ≥ 2
in the summation in Section 15. -/
theorem eLpNorm_iUnion_le_of_local_bounds {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i))
    (hDisj : Pairwise (Disjoint on D)) {f g : X → ℝ} {p q : ℝ≥0∞} {C : ℝ≥0∞}
    (hq₀ : 0 < q.toReal) (hqp : q.toReal ≤ p.toReal)
    (hf : AEStronglyMeasurable f (μ.restrict (⋃ i, D i)))
    (hg : AEStronglyMeasurable g (μ.restrict (⋃ i, D i)))
    (hlocal : ∀ i, eLpNorm f p (μ.restrict (D i)) ≤ C * eLpNorm g q (μ.restrict (D i))) :
    eLpNorm f p (μ.restrict (⋃ i, D i)) ≤ C * eLpNorm g q (μ.restrict (⋃ i, D i)) := by
  have hp₀ := hq₀.trans_le hqp
  let G := fun i => eLpNorm g q (μ.restrict (D i))
  have hdiv : 1 ≤ p.toReal / q.toReal := (one_le_div hq₀).mpr hqp
  apply (ENNReal.rpow_le_rpow_iff hp₀).mp
  rw [eLpNorm_rpow_iUnion D hD hDisj hp₀ hf]
  calc
    _ ≤ ∑ i, (C * G i) ^ p.toReal := Finset.sum_le_sum fun i _ =>
      ENNReal.rpow_le_rpow (hlocal i) hp₀.le
    _ = C ^ p.toReal * ∑ i, (G i ^ q.toReal) ^ (p.toReal / q.toReal) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
        ← ENNReal.rpow_mul, show q.toReal * (p.toReal / q.toReal) = p.toReal by
          rw [← mul_div_assoc]; exact mul_div_cancel_left₀ _ hq₀.ne']
    _ ≤ C ^ p.toReal * (∑ i, G i ^ q.toReal) ^ (p.toReal / q.toReal) :=
      mul_le_mul_right (sum_rpow_le_rpow_sum _ _ hdiv) _
    _ = _ := by
      rw [← eLpNorm_rpow_iUnion D hD hDisj hq₀ hg, ← ENNReal.rpow_mul,
        show q.toReal * (p.toReal / q.toReal) = p.toReal by rw [← mul_div_assoc]; exact mul_div_cancel_left₀ _ hq₀.ne',
        ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]

end IsotropicDrift.Foundations.DirichletCore
