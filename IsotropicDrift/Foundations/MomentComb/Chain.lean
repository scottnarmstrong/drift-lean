/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A second-moment envelope for countably many comparison records -/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.MomentComb

private theorem exp_record_dominates (d I n : ℕ) (p Cₛ C₁ c₁ r B F M H w : ℝ)
    (hp : 0 ≤ p) (hCs : 1 ≤ Cₛ) (hM : 0 < M) (hH : 0 < H) (hw : 0 < w)
    (hcount : (n : ℝ) ≤ 2 * I + 1 + C₁ * B)
    (hweight : -Real.log w ≤ 2 * Real.log 2 * n + c₁ * B + 11 * d * Real.log (3 * r))
    (hcost : Real.log (M / H) ≤ Cₛ * n + 5 ^ d * Cₛ * B + F) :
    (M / H) ^ p ≤ w ^ (1 / 2 : ℝ) *
      Real.exp ((p * Cₛ + 1) * (2 * I + 1) - (1 - Real.log 2) * n +
        (p * Cₛ * 5 ^ d + c₁ / 2 + (p * Cₛ + 1) * C₁) * B + p * F +
        11 * d / 2 * Real.log (3 * r)) := by
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (div_pos hM hH) _) (by positivity)).mp
  rw [Real.log_rpow (div_pos hM hH), Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_rpow hw, Real.log_exp]
  have hcount' := mul_le_mul_of_nonneg_left hcount
    (show 0 ≤ p * Cₛ + 1 from add_nonneg (mul_nonneg hp (zero_le_one.trans hCs)) zero_le_one)
  have hcost' := mul_le_mul_of_nonneg_left hcost hp
  linarith only [hcount', hcost', hweight]

/-- Step 9 of Section 14, proving e.mom.chain from the record estimates.
`ν` is the deterministic weight, `n` is the total number of cubes in a record,
`B` is the sum of its mark counts and `F` is `Φ`. `H` is `2H₀^N`, `M` is `M_b`,
`p` is `Υ`, and `r,s` are `r_b,r_{b-9}`. The realized record in `hrecord`
obeys e.mom.count, e.mom.nu and e.mom.cost. `hexp` is the exponential estimate
for a fixed record in Step 8, `hweights` is the mass bound in Step 7, and `hscale`
is the last numerical scale comparison in Step 9. The witness is the square root
of the countable weighted sum, so a measurable choice of record is unnecessary. -/
theorem comparison_chain {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) (d I : ℕ) (p δ Cₛ C₁ c₁ r s : ℝ) (E : Set Ω)
    (ν : ι → ℝ) (n : ι → ℕ) (B F : ι → Ω → ℝ) (M H : Ω → ℝ)
    (hp : 0 ≤ p) (hCs : 1 ≤ Cₛ) (hr : 0 < r) (hs : 0 < s)
    (hM : ∀ ω ∈ E, 0 < M ω) (hH : ∀ ω ∈ E, 0 < H ω)
    (hB : ∀ i, Measurable (B i)) (hF : ∀ i, Measurable (F i))
    (hrecord : ∀ ω ∈ E, ∃ i, 0 < ν i ∧ (n i : ℝ) ≤ 2 * I + 1 + C₁ * B i ω ∧
      -Real.log (ν i) ≤ 2 * Real.log 2 * n i + c₁ * B i ω + 11 * d * Real.log (3 * r) ∧
      Real.log (M ω / H ω) ≤ Cₛ * n i + 5 ^ d * Cₛ * B i ω + F i ω)
    (hexp : ∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp
      (2 * (p * Cₛ * 5 ^ d + c₁ / 2 + (p * Cₛ + 1) * C₁) * B i ω + 2 * p * F i ω)) ∂P) ≤
        ENNReal.ofReal (Real.exp ((1 + (n i : ℝ)) / 100)))
    (hweights : ∑' i, ENNReal.ofReal (ν i) ≤ ENNReal.ofReal ((3 * r) ^ (d + 1)))
    (hscale : (3 * r) ^ (12 * d + 1) * Real.exp (2 * (p * Cₛ + 1) * (2 * I + 1) + 1) ≤
      s ^ (p * δ / 4)) :
    ∃ Y : Ω → ℝ≥0∞, Measurable Y ∧
      (∀ ω, E.indicator (fun w => ENNReal.ofReal (M w) ^ p) ω ≤
        ENNReal.ofReal (H ω) ^ p * Y ω) ∧
      (∫⁻ ω, Y ω ^ (2 : ℕ) ∂P) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (s ^ (p * δ / 8)) := by
  classical
  let A := p * Cₛ + 1
  let A' := p * Cₛ * 5 ^ d + c₁ / 2 + A * C₁
  let W (i : ι) := ENNReal.ofReal (ν i)
  let S (i : ι) (ω : Ω) := 2 * A' * B i ω + 2 * p * F i ω
  let K (i : ι) := 2 * A * (2 * I + 1) - 2 * (1 - Real.log 2) * n i +
    11 * d * Real.log (3 * r)
  let G (i : ι) (ω : Ω) := ENNReal.ofReal (Real.exp
    (A * (2 * I + 1) - (1 - Real.log 2) * n i + A' * B i ω + p * F i ω +
      11 * d / 2 * Real.log (3 * r)))
  let V (ω : Ω) := ∑' i, W i * G i ω ^ (2 : ℕ)
  let Y (ω : Ω) := V ω ^ (1 / 2 : ℝ)
  have hS (i : ι) : Measurable (fun ω => ENNReal.ofReal (Real.exp (S i ω))) :=
    (Real.continuous_exp.measurable.comp (((hB i).const_mul _).add ((hF i).const_mul _))).ennreal_ofReal
  have hG (i : ι) : Measurable (G i) := by
    apply Measurable.ennreal_ofReal
    apply Real.continuous_exp.measurable.comp
    exact ((measurable_const.add ((hB i).const_mul _)).add ((hF i).const_mul _)).add_const _
  have hV : Measurable V := Measurable.tsum fun i => ((hG i).pow_const (2 : ℕ)).const_mul _
  have hySq (ω : Ω) : Y ω ^ (2 : ℕ) = V ω := by
    dsimp only [Y]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  refine ⟨Y, hV.pow_const _, ?_, ?_⟩
  · intro ω
    by_cases he : ω ∈ E
    · obtain ⟨i, hi, hc, hw, hcost⟩ := hrecord ω he
      have hrow := exp_record_dominates d I (n i) p Cₛ C₁ c₁ r (B i ω) (F i ω)
        (M ω) (H ω) (ν i) hp hCs (hM ω he) (hH ω he) hi hc hw hcost
      have hrow' : ENNReal.ofReal ((M ω / H ω) ^ p) ≤ W i ^ (1 / 2 : ℝ) * G i ω := by
        have h := ENNReal.ofReal_le_ofReal hrow
        rwa [ENNReal.ofReal_mul (Real.rpow_nonneg hi.le _),
          ← ENNReal.ofReal_rpow_of_nonneg hi.le (by norm_num)] at h
      have hYrow : W i ^ (1 / 2 : ℝ) * G i ω ≤ Y ω := by
        change _ ≤ V ω ^ (1 / 2 : ℝ)
        rw [one_div]
        apply (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).mpr
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num only [show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
        have heq : G i ω ^ (2 : ℝ) = G i ω ^ (2 : ℕ) := by
          simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast (G i ω) 2
        rw [heq]
        exact ENNReal.le_tsum (f := fun j => W j * G j ω ^ (2 : ℕ)) i
      rw [Set.indicator_of_mem he]
      have h := mul_le_mul_of_nonneg_left (hrow'.trans hYrow)
        (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (H ω) ^ p from bot_le)
      refine le_trans ?_ h
      rw [ENNReal.ofReal_rpow_of_nonneg (hH ω he).le hp, ← ENNReal.ofReal_mul
        (Real.rpow_nonneg (hH ω he).le _),
        ← Real.mul_rpow (hH ω he).le (div_nonneg (hM ω he).le (hH ω he).le),
        show H ω * (M ω / H ω) = M ω by field_simp [(hH ω he).ne'],
        ← ENNReal.ofReal_rpow_of_nonneg (hM ω he).le hp]
    · rw [Set.indicator_of_notMem he]
      exact bot_le
  · simp_rw [hySq]
    rw [one_div]
    apply (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)).mpr
    have hScale' : ENNReal.ofReal ((3 * r) ^ (12 * d + 1) *
        Real.exp (2 * A * (2 * I + 1) + 1)) ≤
        ENNReal.ofReal (s ^ (p * δ / 8)) ^ (2 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs.le _) (by norm_num),
        ← Real.rpow_mul hs.le, show p * δ / 8 * 2 = p * δ / 4 by ring]
      exact ENNReal.ofReal_le_ofReal hscale
    refine le_trans ?_ hScale'
    let D := (3 * r) ^ (11 * d) * Real.exp (2 * A * (2 * I + 1) + 1)
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    have hrow (i : ι) : (∫⁻ ω, G i ω ^ (2 : ℕ) ∂P) ≤ ENNReal.ofReal D := by
      have hsplit (ω : Ω) : G i ω ^ (2 : ℕ) =
          ENNReal.ofReal (Real.exp (K i)) * ENNReal.ofReal (Real.exp (S i ω)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        dsimp only [G, K, S]
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      simp_rw [hsplit]
      rw [lintegral_const_mul _ (hS i)]
      refine (mul_le_mul_of_nonneg_left (hexp i) bot_le).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      have hrad : Real.exp (11 * d * Real.log (3 * r)) = (3 * r) ^ (11 * d) := by
        rw [← Real.exp_log (pow_pos (by positivity : 0 < 3 * r) (11 * d)), Real.log_pow]
        push_cast
        rfl
      dsimp only [D, K]
      rw [← hrad, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hn : 0 ≤ (n i : ℝ) := Nat.cast_nonneg _
      have hlog : Real.log 2 ≤ (99 / 100 : ℝ) := Real.log_two_lt_d9.le.trans (by norm_num)
      have hcoef := mul_le_mul_of_nonneg_right hlog hn
      linarith only [hcoef, hn]
    have hmeas (i : ι) : Measurable (fun ω => W i * G i ω ^ (2 : ℕ)) :=
      ((hG i).pow_const (2 : ℕ)).const_mul _
    change (∫⁻ ω, ∑' i, W i * G i ω ^ (2 : ℕ) ∂P) ≤ _
    rw [lintegral_tsum fun i => (hmeas i).aemeasurable]
    calc
      _ = ∑' i, W i * ∫⁻ ω, G i ω ^ (2 : ℕ) ∂P := by
        simp_rw [lintegral_const_mul _ ((hG _).pow_const (2 : ℕ))]
      _ ≤ ∑' i, W i * ENNReal.ofReal D := ENNReal.tsum_le_tsum fun i =>
        mul_le_mul_of_nonneg_left (hrow i) bot_le
      _ ≤ ENNReal.ofReal ((3 * r) ^ (d + 1)) * ENNReal.ofReal D := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_of_nonneg_right hweights bot_le
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        dsimp only [D]
        rw [← mul_assoc, ← pow_add, show d + 1 + 11 * d = 12 * d + 1 by omega]

end IsotropicDrift.Foundations.MomentComb

end
