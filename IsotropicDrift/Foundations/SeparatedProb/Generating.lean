/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Exponential

/-! # Positive-degree generating functions for separated failures -/

public section

open MeasureTheory

namespace IsotropicDrift.SeparatedProb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Positive-degree generating function (Section 14), truncated at the
cardinality of the deterministic ground set. -/
@[expose] noncomputable def separatedGenerating (n : ℕ) (v : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, v ^ (i + 1) * X (i + 1) ω

/-- The expectation estimate in Section 14, with a = |A| q. -/
theorem expected_separated_generating (n : ℕ) (v a : ℝ) (X : ℕ → Ω → ℝ)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hi : ∀ k, Integrable (X k) P)
    (hX : ∀ k, (∫ ω, X k ω ∂P) ≤ a ^ k / k.factorial) :
    (∫ ω, separatedGenerating n v X ω ∂P) ≤ Real.exp (v * a) - 1 := by
  unfold separatedGenerating
  rw [integral_finsetSum _ (fun i _ => (hi (i + 1)).const_mul _)]
  have h := Real.sum_le_exp_of_nonneg (mul_nonneg hv ha) (n + 1)
  rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  calc
    _ ≤ ∑ i ∈ Finset.range n, (v * a) ^ (i + 1) / (i + 1).factorial := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_const_mul, mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hX _) (pow_nonneg hv _)
    _ ≤ _ := by linarith only [h]

omit [MeasurableSpace Ω] in
/-- The binomial witness lower bound in Section 14. -/
theorem separated_generating_ge_pow (n R : ℕ) (v : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω)
    (hv : 0 ≤ v) (hR : 1 ≤ R) (hRn : R ≤ n)
    (hX : ∀ k, (R.choose k : ℝ) ≤ X k ω) :
    v ^ R ≤ separatedGenerating n v X ω := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
  unfold separatedGenerating
  have hi : i ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hb := hX (i + 1)
  rw [Nat.choose_self, Nat.cast_one] at hb
  exact (le_mul_of_one_le_right (pow_nonneg hv _) hb).trans
    (Finset.single_le_sum (fun k _ => mul_nonneg (pow_nonneg hv _)
      ((Nat.cast_nonneg _).trans (hX (k + 1)))) hi)

end IsotropicDrift.SeparatedProb
end
