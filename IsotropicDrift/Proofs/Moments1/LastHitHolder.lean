/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import IsotropicDrift.Proofs.Moments1.LastHitWeights
import IsotropicDrift.Proofs.Moments1.HolderSlack
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Hölder bounds for the later stages (Section 14)

The product of the later stage factors is bounded by Hölder's inequality with the weights
`w_j`. Both the no-hit term and the hit terms of (e.mom.last) use the factor bound
`∏ (E Z_j^{Υ/w_j})^{w_j} ≤ exp(∑ a_j)` when `E Z_j^{Υ/w_j} ≤ 1 + a_j`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace IsotropicDrift.Moments1

theorem rpow_div_weight_rpow (z : ℝ≥0∞) (Υ : ℝ) (j : ℕ) :
    (z ^ (Υ / lastHitWeight j)) ^ lastHitWeight j = z ^ Υ := by
  rw [← ENNReal.rpow_mul]
  congr 1
  have := (lastHitWeight_pos j).ne'
  field_simp

/-- `∏_{j∈s} (1 + a_j)^{w_j} ≤ exp ∑_{j∈D} a_j` for `s ⊆ D`, `a ≥ 0` (Section 14). -/
theorem prod_weight_factor_le {D s : Finset ℕ} (hs : s ⊆ D) (a : ℕ → ℝ)
    (ha : ∀ j ∈ D, 0 ≤ a j) :
    ∏ j ∈ s, (1 + a j) ^ lastHitWeight j ≤ Real.exp (∑ j ∈ D, a j) := by
  have h1 : ∀ j ∈ s, (1 + a j) ^ lastHitWeight j ≤ Real.exp (a j) := by
    intro j hj
    have haj := ha j (hs hj)
    have hw0 := (lastHitWeight_pos j).le
    have hw1 := lastHitWeight_le_one j
    calc (1 + a j) ^ lastHitWeight j ≤ (Real.exp (a j)) ^ lastHitWeight j :=
          Real.rpow_le_rpow (by linarith only [haj]) (by linarith only [Real.add_one_le_exp (a j)]) hw0
      _ = Real.exp (a j * lastHitWeight j) := by rw [Real.exp_mul]
      _ ≤ Real.exp (a j) := Real.exp_le_exp.mpr (by nlinarith only [haj, hw1])
  calc ∏ j ∈ s, (1 + a j) ^ lastHitWeight j ≤ ∏ j ∈ s, Real.exp (a j) :=
        prod_le_prod₀ (fun j hj => Real.rpow_nonneg (by linarith only [ha j (hs hj)]) _) h1
    _ = Real.exp (∑ j ∈ s, a j) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ j ∈ D, a j) :=
        Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg hs fun j hj _ => ha j hj)

/-- The factor bound in `ℝ≥0∞`. -/
theorem prod_moment_factor_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Υ : ℝ)
    (Z : ℕ → Ω → ℝ≥0∞) (a : ℕ → ℝ) {D s : Finset ℕ} (hs : s ⊆ D) (ha : ∀ j ∈ D, 0 ≤ a j)
    (hZ : ∀ j ∈ D, ∫⁻ ω, Z j ω ^ (Υ / lastHitWeight j) ∂P ≤ ENNReal.ofReal (1 + a j)) :
    ∏ j ∈ s, (∫⁻ ω, Z j ω ^ (Υ / lastHitWeight j) ∂P) ^ lastHitWeight j ≤
      ENNReal.ofReal (Real.exp (∑ j ∈ D, a j)) := by
  calc ∏ j ∈ s, (∫⁻ ω, Z j ω ^ (Υ / lastHitWeight j) ∂P) ^ lastHitWeight j
      ≤ ∏ j ∈ s, ENNReal.ofReal (1 + a j) ^ lastHitWeight j :=
        prod_le_prod fun j hj =>
          ENNReal.rpow_le_rpow (hZ j (hs hj)) (lastHitWeight_pos j).le
    _ = ENNReal.ofReal (∏ j ∈ s, (1 + a j) ^ lastHitWeight j) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun j hj =>
          Real.rpow_nonneg (by linarith only [ha j (hs hj)]) _]
        refine prod_congr rfl fun j hj => ?_
        exact ENNReal.ofReal_rpow_of_nonneg (by linarith only [ha j (hs hj)])
          (lastHitWeight_pos j).le
    _ ≤ _ := ENNReal.ofReal_le_ofReal (prod_weight_factor_le hs a ha)

/-- The no-hit term: Hölder with the weights `w_j` (Section 14). -/
theorem no_hit_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Υ : ℝ) (Z : ℕ → Ω → ℝ≥0∞) (a : ℕ → ℝ) (D : Finset ℕ)
    (hmeas : ∀ j ∈ D, AEMeasurable (Z j) P) (hw : ∑ j ∈ D, lastHitWeight j ≤ 1)
    (ha : ∀ j ∈ D, 0 ≤ a j)
    (hZ : ∀ j ∈ D, ∫⁻ ω, Z j ω ^ (Υ / lastHitWeight j) ∂P ≤ ENNReal.ofReal (1 + a j)) :
    ∫⁻ ω, ∏ j ∈ D, Z j ω ^ Υ ∂P ≤ ENNReal.ofReal (Real.exp (∑ j ∈ D, a j)) := by
  have h := lintegral_prod_pow_le_of_sum_le_one (μ := P) D
    (f := fun j ω => Z j ω ^ (Υ / lastHitWeight j))
    (fun j hj => (hmeas j hj).pow_const _) (p := lastHitWeight)
    (fun j _ => (lastHitWeight_pos j).le) hw
  simp_rw [rpow_div_weight_rpow] at h
  exact h.trans (prod_moment_factor_le P Υ Z a (subset_refl D) ha hZ)

end IsotropicDrift.Moments1

end
