/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# `hdec`: `L^q` norm of the supremum of a family of errors

`p.update`, Step 7 (Section 11). A countable family of functions `e_i`, each vanishing off a set
`A_i`, with `‖e_i‖_{L^q} ≤ K ‖v‖_{L^q(D_i)}` for pairwise disjoint measurable `D_i`, and `D_i ⊆ Q'`
whenever `A_i` meets `Q`: then `∫_Q (sup_i e_i)^q ≤ K^q ∫_{Q'} v^q`. Only countable additivity over
the disjoint sets `D_i` is used, no measurability of `v`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {α : Type*} [MeasurableSpace α]

/-- The `q`-th power of a supremum is at most the sum of the `q`-th powers. -/
theorem dec_iSup_rpow_le_tsum {ι : Type*} {q : ℝ} (hq : 0 < q) (e : ι → ℝ≥0∞) :
    (⨆ i, e i) ^ q ≤ ∑' i, e i ^ q := by
  have h1 : (⨆ i, e i) ≤ (∑' i, e i ^ q) ^ (1 / q) := by
    refine iSup_le fun i => ?_
    calc e i = (e i ^ q) ^ (1 / q) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
      _ ≤ (∑' i, e i ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow (ENNReal.le_tsum (f := fun i => e i ^ q) i) (by positivity)
  calc (⨆ i, e i) ^ q ≤ ((∑' i, e i ^ q) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow h1 hq.le
    _ = ∑' i, e i ^ q := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- **The `L^q` bound of a supremum of disjointly controlled errors.** -/
theorem dec_family_lintegral {μ : Measure α} {ι : Type*} [Countable ι] {q : ℝ} (hq : 0 < q)
    (e : ι → α → ℝ≥0∞) (v : α → ℝ≥0∞) (A D : ι → Set α) (Q Q' : Set α) (K : ℝ≥0∞) (hQm : MeasurableSet Q) (hQ'm : MeasurableSet Q')
    (hem : ∀ i, AEMeasurable (e i) μ) (hsupp : ∀ i, ∀ᵐ y ∂μ, y ∉ A i → e i y = 0)
    (hnorm : ∀ i, ∫⁻ y, e i y ^ q ∂μ ≤ K ^ q * ∫⁻ y in D i, v y ^ q ∂μ)
    (hgeom : ∀ i, (A i ∩ Q).Nonempty → D i ⊆ Q') (hDm : ∀ i, MeasurableSet (D i))
    (hdisj : Pairwise (Function.onFun Disjoint D)) :
    ∫⁻ y in Q, (⨆ i, e i y) ^ q ∂μ ≤ K ^ q * ∫⁻ y in Q', v y ^ q ∂μ := by
  classical
  have step1 : ∫⁻ y in Q, (⨆ i, e i y) ^ q ∂μ ≤ ∑' i, ∫⁻ y in Q, e i y ^ q ∂μ := by
    calc ∫⁻ y in Q, (⨆ i, e i y) ^ q ∂μ ≤ ∫⁻ y in Q, ∑' i, e i y ^ q ∂μ :=
          lintegral_mono fun y => dec_iSup_rpow_le_tsum hq (fun i => e i y)
      _ = ∑' i, ∫⁻ y in Q, e i y ^ q ∂μ :=
          lintegral_tsum fun i => ((hem i).pow_const q).restrict
  have step2 : ∀ i, ∫⁻ y in Q, e i y ^ q ∂μ ≤
      K ^ q * ∫⁻ y in D i, (Q'.indicator fun y => v y ^ q) y ∂μ := by
    intro i
    by_cases hi : (A i ∩ Q).Nonempty
    · calc ∫⁻ y in Q, e i y ^ q ∂μ ≤ ∫⁻ y, e i y ^ q ∂μ := setLIntegral_le_lintegral _ _
        _ ≤ K ^ q * ∫⁻ y in D i, v y ^ q ∂μ := hnorm i
        _ = K ^ q * ∫⁻ y in D i, (Q'.indicator fun y => v y ^ q) y ∂μ := by
          congr 1
          refine setLIntegral_congr_fun (hDm i) fun y hy => ?_
          rw [indicator_of_mem (hgeom i hi hy)]
    · have h0 : ∀ᵐ y ∂μ.restrict Q, e i y ^ q = 0 := by
        refine (ae_restrict_iff' hQm).mpr ?_
        filter_upwards [hsupp i] with y hy hyQ
        rw [hy (fun hA => hi ⟨y, hA, hyQ⟩), ENNReal.zero_rpow_of_pos hq]
      rw [lintegral_congr_ae h0, lintegral_zero]
      exact zero_le
  have step3 : ∑' i, ∫⁻ y in D i, (Q'.indicator fun y => v y ^ q) y ∂μ ≤
      ∫⁻ y in Q', v y ^ q ∂μ := by
    rw [← lintegral_iUnion hDm hdisj, ← lintegral_indicator hQ'm]
    exact setLIntegral_le_lintegral _ _
  calc ∫⁻ y in Q, (⨆ i, e i y) ^ q ∂μ ≤ ∑' i, ∫⁻ y in Q, e i y ^ q ∂μ := step1
    _ ≤ ∑' i, K ^ q * ∫⁻ y in D i, (Q'.indicator fun y => v y ^ q) y ∂μ :=
        ENNReal.tsum_le_tsum step2
    _ = K ^ q * ∑' i, ∫⁻ y in D i, (Q'.indicator fun y => v y ^ q) y ∂μ := ENNReal.tsum_mul_left
    _ ≤ K ^ q * ∫⁻ y in Q', v y ^ q ∂μ := by gcongr

end IsotropicDrift.Construction

end
