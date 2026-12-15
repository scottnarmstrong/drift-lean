/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.SubGaussian

/-! # Hoeffding bounds for finite sums of centered, bounded variables -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {s : Finset ι} {X : ι → Ω → ℝ} {b : ι → ℝ}

private theorem hasSubgaussianMGF_finsetSum
    (hind : iIndepFun (fun i : s => X i) P)
    (hm : ∀ i ∈ s, AEMeasurable (X i) P)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-b i) (b i))
    (hc : ∀ i ∈ s, (∫ ω, X i ω ∂P) = 0) :
    HasSubgaussianMGF (fun ω => ∑ i ∈ s, X i ω)
      (∑ i ∈ s, ‖b i‖₊ ^ 2) P := by
  classical
  have h : HasSubgaussianMGF (fun ω => ∑ i : s, X i ω)
      (∑ i : s, ‖b i‖₊ ^ 2) P := by
    apply HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ)
    intro i _
    have hi := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hm i i.2) (hb i i.2) (hc i i.2)
    have he : ‖b i - -b i‖₊ / 2 = ‖b i‖₊ := by
      rw [sub_neg_eq_add, ← two_mul, nnnorm_mul]
      simp
    rwa [he] at hi
  rw [Finset.sum_coe_sort s (fun i => ‖b i‖₊ ^ 2)] at h
  exact h.congr (ae_of_all _ fun ω => Finset.sum_attach s (fun i => X i ω))

private theorem coe_sum_nnnorm_sq :
    ((∑ i ∈ s, ‖b i‖₊ ^ 2 : ℝ≥0) : ℝ) = ∑ i ∈ s, b i ^ 2 := by
  push_cast
  simp only [Real.norm_eq_abs, sq_abs]

/-- One-sided Hoeffding bound in real-valued probability. -/
theorem measureReal_finsetSum_ge_le_hoeffding
    (hind : iIndepFun (fun i : s => X i) P)
    (hm : ∀ i ∈ s, AEMeasurable (X i) P)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-b i) (b i))
    (hc : ∀ i ∈ s, (∫ ω, X i ω ∂P) = 0)
    (_hvar : 0 < ∑ i ∈ s, b i ^ 2) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-u ^ 2 / (2 * ∑ i ∈ s, b i ^ 2)) := by
  simpa only [coe_sum_nnnorm_sq] using (hasSubgaussianMGF_finsetSum hind hm hb hc).measure_ge_le hu

/-- One-sided Hoeffding bound in extended nonnegative probability. -/
theorem measure_finsetSum_ge_le_hoeffding
    (hind : iIndepFun (fun i : s => X i) P)
    (hm : ∀ i ∈ s, AEMeasurable (X i) P)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-b i) (b i))
    (hc : ∀ i ∈ s, (∫ ω, X i ω ∂P) = 0)
    (hvar : 0 < ∑ i ∈ s, b i ^ 2) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ ∑ i ∈ s, X i ω} ≤
      ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ∑ i ∈ s, b i ^ 2))) := by
  rw [← ofReal_measureReal (μ := P) (s := {ω | u ≤ ∑ i ∈ s, X i ω})]
  exact ENNReal.ofReal_le_ofReal (measureReal_finsetSum_ge_le_hoeffding hind hm hb hc hvar hu)

/-- Two-sided Hoeffding bound in real-valued probability. -/
theorem measureReal_abs_finsetSum_ge_le_hoeffding
    (hind : iIndepFun (fun i : s => X i) P)
    (hm : ∀ i ∈ s, AEMeasurable (X i) P)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-b i) (b i))
    (hc : ∀ i ∈ s, (∫ ω, X i ω ∂P) = 0)
    (_hvar : 0 < ∑ i ∈ s, b i ^ 2) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-u ^ 2 / (2 * ∑ i ∈ s, b i ^ 2)) := by
  have h := hasSubgaussianMGF_finsetSum hind hm hb hc
  have he : {ω | u ≤ |∑ i ∈ s, X i ω|} =
      {ω | u ≤ ∑ i ∈ s, X i ω} ∪ {ω | u ≤ -(∑ i ∈ s, X i ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, abs_eq_max_neg, le_max_iff]
  rw [he, two_mul, ← coe_sum_nnnorm_sq]
  exact (measureReal_union_le _ _).trans
    (add_le_add (h.measure_ge_le hu) (h.neg.measure_ge_le hu))

/-- Two-sided Hoeffding bound in extended nonnegative probability. -/
theorem measure_abs_finsetSum_ge_le_hoeffding
    (hind : iIndepFun (fun i : s => X i) P)
    (hm : ∀ i ∈ s, AEMeasurable (X i) P)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-b i) (b i))
    (hc : ∀ i ∈ s, (∫ ω, X i ω ∂P) = 0)
    (hvar : 0 < ∑ i ∈ s, b i ^ 2) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |∑ i ∈ s, X i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * ∑ i ∈ s, b i ^ 2))) := by
  rw [← ofReal_measureReal (μ := P) (s := {ω | u ≤ |∑ i ∈ s, X i ω|})]
  exact ENNReal.ofReal_le_ofReal (measureReal_abs_finsetSum_ge_le_hoeffding hind hm hb hc hvar hu)

end IsotropicDrift.Foundations
