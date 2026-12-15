/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The per-box Markov bound

The estimate in Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

open MeasureTheory Finset
open scoped ENNReal

private theorem measure_sup_gt_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (X : ι → Ω → ℝ≥0∞) (U : ℕ) {T : ℝ} (hT : 0 < T)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (hM : ∀ i ∈ s, (∫⁻ ω, X i ω ^ U ∂P) ≤ ENNReal.ofReal (4 * (2 : ℝ)^U)) :
    P (⋃ i ∈ s, {ω | ENNReal.ofReal T < X i ω}) ≤
      ENNReal.ofReal (4 * (s.card : ℝ) * (2 / T) ^ U) := by
  have hTpos : 0 < T ^ U := pow_pos hT _
  have hb i (hi : i ∈ s) :
      P {ω | ENNReal.ofReal T < X i ω} ≤ ENNReal.ofReal (4 * (2 / T)^U) := by
    have hsub : {ω | ENNReal.ofReal T < X i ω} ⊆
        {ω | ENNReal.ofReal (T ^ U) ≤ ((X i) ^ U) ω} := by
      intro ω hω
      change ENNReal.ofReal (T ^ U) ≤ X i ω ^ U
      rw [ENNReal.ofReal_pow hT.le]
      exact pow_le_pow_left' hω.le _
    have hh := meas_ge_le_lintegral_div ((hX i hi).pow_const U)
      (ε := ENNReal.ofReal (T ^ U)) (by simp [hTpos.not_ge]) ENNReal.ofReal_ne_top
    refine ((measure_mono hsub).trans hh).trans ?_
    have hh' : (∫⁻ ω, ((X i) ^ U) ω ∂P) ≤ ENNReal.ofReal (4 * (2 : ℝ)^U) := hM i hi
    refine (ENNReal.div_le_div_right hh' _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos hTpos, div_pow, mul_div_assoc]
  calc
    _ ≤ ∑ i ∈ s, P {ω | ENNReal.ofReal T < X i ω} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ s, ENNReal.ofReal (4 * (2 / T)^U) := sum_le_sum hb
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring

/-- The per-box bound of Section 15. The indices combine the unit
cells and the at most ten dates. X is the unit-cell supremum of the maximum
of the density and its inverse. The moment input follows from H6
(Section 3, proved in Section 14, Proposition p.moments)
by bounding the power of the maximum by the sum of the two powers. -/
theorem measure_box_marked {d : ℕ} (K : DimensionalConstants d) (hd : 3 ≤ d)
    {α : ℝ} (hα : 1 < α) :
    let U := K.upsilon α
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (D : ℝ), 1 ≤ D →
        let H := D ^ (1 - K.tau α / 8)
        let T := (1 / 4 : ℝ) * (D / 2) ^ K.delta α
        ∀ (s : Finset ι) (X : ι → Ω → ℝ≥0∞),
          (s.card : ℝ) ≤ 10 * (H + 2) ^ d →
          (∀ i ∈ s, AEMeasurable (X i) P) →
          (∀ i ∈ s, (∫⁻ ω, X i ω ^ U ∂P) ≤ ENNReal.ofReal (4 * (2 : ℝ)^U)) →
          P (⋃ i ∈ s, {ω | ENNReal.ofReal T < X i ω}) ≤
                ENNReal.ofReal (40 * (H + 2) ^ d * (2 / T)^U) ∧
          P (⋃ i ∈ s, {ω | ENNReal.ofReal T < X i ω}) ≤
                ENNReal.ofReal (C * D ^ (-(100000 * d : ℝ))) := by
  dsimp only
  let U := K.upsilon α
  let δ := K.delta α
  let τ := K.tau α
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hbig : 4 * 10 ^ 5 * (d : ℝ) ≤ (U : ℝ) * δ := (K.upsilon_bounds hd hα).2.2.1
  have hτ := K.tau_pos hα
  let C := 40 * (3 : ℝ)^d * (8 : ℝ)^U * (2 : ℝ) ^ (δ * (U : ℝ))
  refine ⟨C, by positivity, ?_⟩
  intro Ω ι _ P D hD s X hcard hX hM
  let H := D ^ (1 - τ / 8)
  let T := (1 / 4 : ℝ) * (D / 2) ^ δ
  have hDp := zero_lt_one.trans_le hD
  have hT : 0 < T := by dsimp [T]; positivity
  have h := measure_sup_gt_le s X U hT hX hM
  have hc : 4 * (s.card : ℝ) * (2 / T)^U ≤ 40 * (H + 2)^d * (2 / T)^U := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hh := mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 4)
    linarith only [hh]
  have h₁ := h.trans (ENNReal.ofReal_le_ofReal hc)
  refine ⟨h₁, h₁.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hH : H ≤ D := by
    have h := Real.rpow_le_rpow_of_exponent_le hD (show 1 - τ / 8 ≤ 1 by linarith only [hτ])
    exact h.trans_eq (Real.rpow_one D)
  have hcount : (H + 2)^d ≤ (3 * D)^d :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hH, hD]) _
  have hp : (2 / T) ^ U = ((8 : ℝ)^U * (2 : ℝ) ^ (δ * (U : ℝ))) * D ^ (-(δ * (U : ℝ))) := by
    have ht : 2 / T = 8 * ((2 : ℝ)^δ * D ^ (-δ)) := by
      dsimp [T]
      rw [Real.div_rpow hDp.le (by norm_num), Real.rpow_neg hDp.le]
      have hx := (Real.rpow_pos_of_pos hDp δ).ne'
      have hy := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) δ).ne'
      field_simp
      norm_num
    rw [ht, mul_pow, mul_pow, ← Real.rpow_natCast (x := (2 : ℝ)^δ), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (x := D ^ (-δ)), ← Real.rpow_mul hDp.le, neg_mul, mul_assoc]
  calc
    _ ≤ 40 * (3 * D)^d * (2 / T)^U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (by norm_num)) (by positivity)
    _ = C * D ^ ((d : ℝ) - δ * (U : ℝ)) := by
      rw [hp, mul_pow, ← Real.rpow_natCast (x := D), sub_eq_add_neg, Real.rpow_add hDp]
      dsimp [C]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD (by
      rw [mul_comm δ]
      linarith only [hbig, hd'])) (by positivity)

end IsotropicDrift.CoverProb
