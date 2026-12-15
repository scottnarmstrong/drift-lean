/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import IsotropicDrift.Foundations.Gamma.Moments
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Monotonicity, sums and maxima for exponential upper tails -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Exponential tail bounds pass to smaller variables and larger scales. -/
theorem tail_le_exp_of_le {X Y : Ω → ℝ≥0∞} (hXY : X ≤ᵐ[P] Y)
    {A B : ℝ} (hAB : A ≤ B)
    (hY : ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * A) < Y ω} ≤
      ENNReal.ofReal (Real.exp (-t))) :
    ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * B) < X ω} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  intro t ht
  have hscale := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hAB (zero_le_one.trans ht))
  refine (measure_mono_ae (hXY.mono fun ω hω hmem => ?_)).trans (hY t ht)
  exact (hscale.trans_lt hmem).trans_le hω

section Sums

variable [IsProbabilityMeasure P]

private theorem tail_of_linear_moment_bound {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P)
    {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ p : ℝ, 1 ≤ p → (∫⁻ ω, X ω ^ p ∂P) ^ p⁻¹ ≤ ENNReal.ofReal ((1 + Real.exp (-1)) * p * A)) :
    ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * ((Real.exp 1 + 1) * A)) < X ω} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  rcases hA.eq_or_lt with hA | hA
  · subst A
    have h := hm 1 le_rfl
    simp only [ENNReal.rpow_one, inv_one, mul_zero, ENNReal.ofReal_zero] at h
    have hae : X =ᵐ[P] 0 := (lintegral_eq_zero_iff' hX).mp (le_antisymm h bot_le)
    apply tail_le_exp_of_le hae.le (le_refl _)
    intro t _
    simp only [mul_zero, ENNReal.ofReal_zero, Pi.zero_apply, lt_self_iff_false, ofPred_false,
      measure_empty, zero_le]
  · have hcoef : 0 < 1 + Real.exp (-1) := by positivity
    have h' := tail_of_lintegral_rpow_le hX (mul_pos hcoef hA) (D := 1) le_rfl
      (fun p hp => by
        rw [show p * ((1 + Real.exp (-1)) * A) = (1 + Real.exp (-1)) * p * A by ring]
        exact hm p hp)
    have he : Real.exp 1 * (1 + Real.exp (-1)) = Real.exp 1 + 1 := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rwa [mul_one, ← mul_assoc, he] at h'

/-- A sum of two variables with exponential tails has scale at most `(e + 1) (A + B)`. -/
theorem tail_add_le_exp {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hXt : ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * A) < X ω} ≤
      ENNReal.ofReal (Real.exp (-t)))
    (hYt : ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * B) < Y ω} ≤
      ENNReal.ofReal (Real.exp (-t))) :
    ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * ((Real.exp 1 + 1) * (A + B))) < X ω + Y ω} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  apply tail_of_linear_moment_bound (hX.add hY) (add_nonneg hA hB)
  intro p hp
  have hcoef : 0 ≤ (1 + Real.exp (-1)) * p := mul_nonneg (by positivity) (zero_le_one.trans hp)
  calc
    _ ≤ (∫⁻ ω, X ω ^ p ∂P) ^ p⁻¹ + (∫⁻ ω, Y ω ^ p ∂P) ^ p⁻¹ := by
      simpa only [one_div, Pi.add_apply] using ENNReal.lintegral_Lp_add_le hX hY hp
    _ ≤ ENNReal.ofReal ((1 + Real.exp (-1)) * p * A) + ENNReal.ofReal ((1 + Real.exp (-1)) * p * B) :=
      add_le_add (lintegral_rpow_le_of_tail_one_add_exp_neg_one hX hA hXt hp)
        (lintegral_rpow_le_of_tail_one_add_exp_neg_one hY hB hYt hp)
    _ = _ := by rw [← ENNReal.ofReal_add (mul_nonneg hcoef hA) (mul_nonneg hcoef hB), ← mul_add]

private theorem lintegral_rpow_finsetSum_le {ι : Type*} {X : ι → Ω → ℝ≥0∞}
    {A : ι → ℝ} (hA : ∀ i, 0 ≤ A i) (hX : ∀ i, AEMeasurable (X i) P)
    {p : ℝ} (hp : 1 ≤ p)
    (hm : ∀ i, (∫⁻ ω, X i ω ^ p ∂P) ^ p⁻¹ ≤ ENNReal.ofReal ((1 + Real.exp (-1)) * p * A i))
    (s : Finset ι) :
    (∫⁻ ω, (∑ i ∈ s, X i ω) ^ p ∂P) ^ p⁻¹ ≤ ENNReal.ofReal ((1 + Real.exp (-1)) * p * ∑ i ∈ s, A i) := by
  classical
  have hcoef : 0 ≤ (1 + Real.exp (-1)) * p := mul_nonneg (by positivity) (zero_le_one.trans hp)
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp),
      ENNReal.zero_rpow_of_pos (inv_pos.mpr (zero_lt_one.trans_le hp))]
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    have hs : AEMeasurable (fun ω => ∑ j ∈ s, X j ω) P :=
      Finset.aemeasurable_fun_sum s (fun j _ => hX j)
    calc
      _ ≤ (∫⁻ ω, X i ω ^ p ∂P) ^ p⁻¹ + (∫⁻ ω, (∑ j ∈ s, X j ω) ^ p ∂P) ^ p⁻¹ := by
        simpa only [one_div, Pi.add_apply] using ENNReal.lintegral_Lp_add_le (hX i) hs hp
      _ ≤ ENNReal.ofReal ((1 + Real.exp (-1)) * p * A i) +
          ENNReal.ofReal ((1 + Real.exp (-1)) * p * ∑ j ∈ s, A j) :=
        add_le_add (hm i) ih
      _ = _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg hcoef (hA i))
          (mul_nonneg hcoef (Finset.sum_nonneg fun j _ => hA j)), ← mul_add]

private theorem lintegral_rpow_tsum_le {ι : Type*} [Countable ι] {X : ι → Ω → ℝ≥0∞}
    {A : ι → ℝ} (hA : ∀ i, 0 ≤ A i) (hAs : Summable A) (hX : ∀ i, AEMeasurable (X i) P)
    {p : ℝ} (hp : 1 ≤ p)
    (hm : ∀ i, (∫⁻ ω, X i ω ^ p ∂P) ^ p⁻¹ ≤ ENNReal.ofReal ((1 + Real.exp (-1)) * p * A i)) :
    (∫⁻ ω, (∑' i, X i ω) ^ p ∂P) ^ p⁻¹ ≤ ENNReal.ofReal ((1 + Real.exp (-1)) * p * ∑' i, A i) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsum_mono (ω : Ω) : Monotone (fun s : Finset ι => ∑ i ∈ s, X i ω) :=
    fun _ _ hst => Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => bot_le
  have hrpow (ω : Ω) : (∑' i, X i ω) ^ p = ⨆ s : Finset ι, (∑ i ∈ s, X i ω) ^ p := by
    rw [ENNReal.tsum_eq_iSup_sum]
    apply le_antisymm
    · apply (ENNReal.le_rpow_inv_iff hp0).mp
      exact iSup_le fun s => (ENNReal.le_rpow_inv_iff hp0).mpr
        (le_iSup (fun r : Finset ι => (∑ i ∈ r, X i ω) ^ p) s)
    · exact iSup_le fun s =>
        ENNReal.rpow_le_rpow (le_iSup (fun r : Finset ι => ∑ i ∈ r, X i ω) s) hp0.le
  apply (ENNReal.rpow_inv_le_iff hp0).mpr
  simp_rw [hrpow]
  have hmeas (s : Finset ι) : AEMeasurable (fun ω => (∑ i ∈ s, X i ω) ^ p) P := by
    exact (Finset.aemeasurable_fun_sum s (fun i _ => hX i)).pow_const p
  rw [lintegral_iSup_directed hmeas ?_]
  · refine iSup_le fun s => (ENNReal.rpow_inv_le_iff hp0).mp
      ((lintegral_rpow_finsetSum_le hA hX hp hm s).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_left (hAs.sum_le_tsum _ fun i _ => hA i) (by positivity)
  · intro s r
    exact ⟨s ∪ r, fun ω => ENNReal.rpow_le_rpow (hsum_mono ω Finset.subset_union_left) hp0.le,
      fun ω => ENNReal.rpow_le_rpow (hsum_mono ω Finset.subset_union_right) hp0.le⟩

/-- A countable sum has exponential tails at scale `(e + 1) ∑' i, A i`. -/
theorem tail_tsum_le_exp {ι : Type*} [Countable ι] {X : ι → Ω → ℝ≥0∞}
    {A : ι → ℝ} (hA : ∀ i, 0 ≤ A i) (hAs : Summable A) (hX : ∀ i, AEMeasurable (X i) P)
    (hXt : ∀ (i : ι) (t : ℝ), 1 ≤ t → P {ω | ENNReal.ofReal (t * A i) < X i ω} ≤
      ENNReal.ofReal (Real.exp (-t))) :
    ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * ((Real.exp 1 + 1) * ∑' i, A i)) <
      ∑' i, X i ω} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  apply tail_of_linear_moment_bound (AEMeasurable.tsum hX) (tsum_nonneg hA)
  intro p hp
  exact lintegral_rpow_tsum_le hA hAs hX hp
    (fun i => lintegral_rpow_le_of_tail_one_add_exp_neg_one (hX i) (hA i) (hXt i) hp)

end Sums

/-- A maximum over `N` variables with common tail scale `A` has scale `(1 + log N) A`. -/
theorem tail_finset_sup_le_exp {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ≥0∞) {A : ℝ}
    (hX : ∀ i ∈ s, ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * A) < X i ω} ≤
      ENNReal.ofReal (Real.exp (-t))) :
    ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * ((1 + Real.log s.card) * A)) <
      s.sup (fun i => X i ω)} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  intro t ht
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hcard : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have hlog : 0 ≤ Real.log (s.card : ℝ) := Real.log_nonneg hcard
  let u := t * (1 + Real.log (s.card : ℝ))
  have hu : 1 ≤ u := ht.trans (le_mul_of_one_le_right (zero_le_one.trans ht) (by linarith only [hlog]))
  have hset : {ω | ENNReal.ofReal (t * ((1 + Real.log s.card) * A)) < s.sup (fun i => X i ω)} =
      ⋃ i ∈ s, {ω | ENNReal.ofReal (u * A) < X i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.lt_sup_iff, Set.mem_iUnion, u, mul_assoc, exists_prop]
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (Real.exp (-u)) :=
      Finset.sum_le_sum fun i hi => hX i hi u hu
    _ = ENNReal.ofReal ((s.card : ℝ) * Real.exp (-u)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
      simp
    _ ≤ ENNReal.ofReal (Real.exp (-t)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.exp_log (zero_lt_one.trans_le hcard), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmul := le_mul_of_one_le_left hlog ht
      dsimp [u]
      rw [mul_add, mul_one]
      linarith only [hmul]

end IsotropicDrift.Foundations
