/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import IsotropicDrift.Foundations.Params.Exponents

/-!
# Passing from block moments to the two concentration tests

The Markov and union bounds in Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

open MeasureTheory Finset
open scoped ENNReal

private theorem measure_norm_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {q : ℕ} (hq : q ≠ 0) (hf : MemLp f q P) {t : ℝ} (ht : 0 < t) :
    P {ω | t < |f ω|} ≤ ENNReal.ofReal ((lpNorm f q P / t) ^ q) := by
  have hpos : 0 < t ^ q := pow_pos ht _
  have hsm := hf.aestronglyMeasurable.norm.pow q
  have h := meas_ge_le_lintegral_div
    (hsm.aemeasurable.ennreal_ofReal) (ε := ENNReal.ofReal (t ^ q))
    (by simp [hpos.not_ge]) ENNReal.ofReal_ne_top
  have hsub : {ω | t < |f ω|} ⊆
      {ω | ENNReal.ofReal (t ^ q) ≤ ENNReal.ofReal (‖f ω‖ ^ q)} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le (le_of_lt hω) q)
  refine (measure_mono hsub).trans (h.trans_eq ?_)
  change (∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ q) ∂P) / ENNReal.ofReal (t ^ q) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow hq)
    (Filter.Eventually.of_forall (fun _ => pow_nonneg (norm_nonneg _) _)),
    ← ENNReal.ofReal_div_of_pos hpos, div_pow]
  congr 1
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hq) (by simp)
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  let a := ∫ x, ‖f x‖ ^ q ∂P
  have ha : 0 ≤ a := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have heq : (a ^ (q : ℝ)⁻¹) ^ q = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq), Real.rpow_one]
  change a / _ = (a ^ (q : ℝ)⁻¹) ^ q / _
  rw [heq]

/-- There are at most two dates and D^d blocks in Section 15.
For the second test, the stationary second moment is at most five by H6
(Section 3, proved in Section 14, Proposition p.moments).
The input norm bound is Section 15. -/
theorem measure_block_tests_fail {d : ℕ} (K : DimensionalConstants d) (hd : 3 ≤ d)
    {α : ℝ} (hα : 1 < α) (C : ℝ) (hC : 0 < C) :
    let τ := K.tau α
    let q : ℕ := 2 * ⌈48000 * (d : ℝ) / τ ^ 2⌉₊
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (D : ℝ), 1 ≤ D → ∀ (s : Finset ι) (X₁ X₂ : ι → Ω → ℝ) (m₁ m₂ : ι → ℝ),
      (s.card : ℝ) ≤ 2 * D ^ d →
      (∀ i ∈ s, m₂ i ≤ 5) →
      (∀ i ∈ s, MemLp (fun ω => X₁ i ω - m₁ i) q P ∧
        MemLp (fun ω => X₂ i ω - m₂ i) q P) →
      (∀ i ∈ s, lpNorm (fun ω => X₁ i ω - m₁ i) q P ≤ C * D ^ (-3 * τ ^ 2 / 8) ∧
        lpNorm (fun ω => X₂ i ω - m₂ i) q P ≤ C * D ^ (-3 * τ ^ 2 / 8)) →
      P (⋃ i ∈ s, {ω | (1 / 2 : ℝ) * D ^ (-τ ^ 2 / 4) < |X₁ i ω - m₁ i| ∨ 9 < X₂ i ω}) ≤
        ENNReal.ofReal (B * D ^ (-(11999 * d : ℝ))) := by
  dsimp only
  let τ := K.tau α
  let q : ℕ := 2 * ⌈48000 * (d : ℝ) / τ ^ 2⌉₊
  have ht : 0 < τ := K.tau_pos hα
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : q ≠ 0 := by
    have hh : 0 < ⌈48000 * (d : ℝ) / τ ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    dsimp [q]
    omega
  have hqexp : 12000 * (d : ℝ) ≤ (q : ℝ) * (τ ^ 2 / 8) := by
    have hh := Nat.le_ceil (48000 * (d : ℝ) / τ ^ 2)
    have hh' := (div_le_iff₀ (sq_pos_of_pos ht)).1 hh
    dsimp [q]
    push_cast
    nlinarith only [hh']
  refine ⟨4 * (2 * C) ^ q, by positivity, ?_⟩
  intro Ω ι _ P D hD s X₁ X₂ m₁ m₂ hcount hmean hmem hnorm
  have hDp : 0 < D := zero_lt_one.trans_le hD
  let t := (1 / 2 : ℝ) * D ^ (-τ ^ 2 / 4)
  have htp : 0 < t := by positivity
  have ht₁ : t ≤ 1 / 2 := by
    have he : -τ ^ 2 / 4 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg τ)) (by norm_num)
    have hh := Real.rpow_le_one_of_one_le_of_nonpos hD he
    dsimp [t]
    linarith only [hh]
  have htail {f : Ω → ℝ} (hf : MemLp f q P) (hb : lpNorm f q P ≤ C * D ^ (-3 * τ ^ 2 / 8)) :
      P {ω | t < |f ω|} ≤ ENNReal.ofReal ((2 * C) ^ q * D ^ (-(12000 * d : ℝ))) := by
    apply (measure_norm_gt_le hq hf htp).trans
    apply ENNReal.ofReal_le_ofReal
    have hratio : (C * D ^ (-3 * τ ^ 2 / 8)) / t = (2 * C) * D ^ (-τ ^ 2 / 8) := by
      dsimp only [t]
      rw [mul_comm (1 / 2 : ℝ), div_mul_eq_div_div, mul_div_assoc, ← Real.rpow_sub hDp]
      rw [show -3 * τ ^ 2 / 8 - (-τ ^ 2 / 4) = -τ ^ 2 / 8 by ring]
      ring
    calc
      _ ≤ ((C * D ^ (-3 * τ ^ 2 / 8)) / t) ^ q :=
        pow_le_pow_left₀ (div_nonneg lpNorm_nonneg htp.le) (div_le_div_of_nonneg_right hb htp.le) _
      _ = (2 * C) ^ q * D ^ ((-τ ^ 2 / 8) * (q : ℝ)) := by
        rw [hratio, mul_pow, ← Real.rpow_natCast (x := D ^ (-τ ^ 2 / 8)), ← Real.rpow_mul hDp.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD
        (by nlinarith only [hqexp])) (by positivity)
  calc
    _ ≤ ∑ i ∈ s, P {ω | t < |X₁ i ω - m₁ i| ∨ 9 < X₂ i ω} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ s, ENNReal.ofReal (2 * ((2 * C) ^ q * D ^ (-(12000 * d : ℝ)))) := by
      apply sum_le_sum
      intro i hi
      have hsub : {ω | t < |X₁ i ω - m₁ i| ∨ 9 < X₂ i ω} ⊆
          {ω | t < |X₁ i ω - m₁ i|} ∪ {ω | t < |X₂ i ω - m₂ i|} := by
        intro ω h
        rcases h with h | h
        · exact Or.inl h
        · apply Or.inr
          change t < |X₂ i ω - m₂ i|
          exact (show t < X₂ i ω - m₂ i by linarith only [ht₁, hmean i hi, h]).trans_le (le_abs_self _)
      have h₁ := htail (hmem i hi).1 (hnorm i hi).1
      have h₂ := htail (hmem i hi).2 (hnorm i hi).2
      exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
        ((add_le_add h₁ h₂).trans_eq (by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring))
    _ = ENNReal.ofReal ((s.card : ℝ) * (2 * ((2 * C) ^ q * D ^ (-(12000 * d : ℝ))))) := by
      rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast (x := D), show -(11999 * d : ℝ) = (d : ℝ) + -(12000 * d : ℝ) by ring,
        Real.rpow_add hDp]
      ring

end IsotropicDrift.CoverProb
