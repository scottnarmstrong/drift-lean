/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Duality of `L^q` and `L^{q'}`: the supremum over test functions

Section 11, "the supremum over `φ` gives `X ≤ C e_ov`": on a probability space, if
`|∫ φ g| ≤ B` for every `φ` with `‖φ‖_{L^{q'}} ≤ 1` that vanishes where `g` does, then
`‖g‖_{L^q} ≤ B`. The extremal test function is `φ = g |g|^{q-2} / ‖g‖_q^{q-1}`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlapDual

variable {α : Type*}

/-- The extremal test function `g |g|^{q-2} / N^{q-1}` of the duality. -/
@[expose] noncomputable def dualTest (q N : ℝ) (g : α → ℝ) (x : α) : ℝ :=
  g x * |g x| ^ (q - 2) / N ^ (q - 1)

theorem dualTest_zero {q N : ℝ} {g : α → ℝ} {x : α} (h : g x = 0) : dualTest q N g x = 0 := by
  simp [dualTest, h]

theorem dualTest_mul {q N : ℝ} (hq : 1 < q) (g : α → ℝ) (x : α) :
    dualTest q N g x * g x = |g x| ^ q / N ^ (q - 1) := by
  by_cases h : g x = 0
  · simp [dualTest, h, Real.zero_rpow (show q ≠ 0 by linarith)]
  · have ha : 0 < |g x| := abs_pos.mpr h
    unfold dualTest
    have : |g x| ^ q = |g x| ^ (q - 2) * |g x| ^ (2 : ℝ) := by
      rw [← Real.rpow_add ha]; ring_nf
    rw [this, Real.rpow_two, sq_abs]
    field_simp

theorem abs_dualTest_rpow {q q' N : ℝ} (hq : 1 < q) (hq' : 0 < q') (hqq : (q - 1) * q' = q)
    (hN : 0 < N) (g : α → ℝ) (x : α) : |dualTest q N g x| ^ q' = |g x| ^ q / N ^ q := by
  by_cases h : g x = 0
  · simp [dualTest, h, Real.zero_rpow hq'.ne', Real.zero_rpow (show q ≠ 0 by linarith)]
  · have ha : 0 < |g x| := abs_pos.mpr h
    have habs : |dualTest q N g x| = |g x| ^ (q - 1) / N ^ (q - 1) := by
      unfold dualTest
      rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ha _),
        abs_of_pos (Real.rpow_pos_of_pos hN _), ← Real.rpow_one_add' ha.le (by linarith)]
      ring_nf
    rw [habs, Real.div_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hN.le _),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hN.le, hqq]

/-- **Duality** (Section 11). On a probability space, with `q > 1`, `(q-1)q' = q`: if
`∫ φ g ≤ B` for every `φ` with `‖φ‖_{q'} ≤ 1` vanishing where `g` does, then `‖g‖_q ≤ B`. -/
theorem eLpNorm_le_of_dual [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {q q' : ℝ} (hq : 1 < q) (hq' : 0 < q') (hqq : (q - 1) * q' = q) {g : α → ℝ}
    (hg : MemLp g (ENNReal.ofReal q) μ) {B : ℝ}
    (h : ∀ φ : α → ℝ, MemLp φ (ENNReal.ofReal q') μ → eLpNorm φ (ENNReal.ofReal q') μ ≤ 1 →
      (∀ x, g x = 0 → φ x = 0) → ∫ x, φ x * g x ∂μ ≤ B) :
    eLpNorm g (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B := by
  have hq0 : ENNReal.ofReal q ≠ 0 := by simp; linarith
  have hqt : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqtr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal (by linarith)
  have hq'0 : ENNReal.ofReal q' ≠ 0 := by simpa using hq'
  have hq't : ENNReal.ofReal q' ≠ ∞ := ENNReal.ofReal_ne_top
  have hq'tr : (ENNReal.ofReal q').toReal = q' := ENNReal.toReal_ofReal hq'.le
  set N : ℝ := (eLpNorm g (ENNReal.ofReal q) μ).toReal with hN
  have hfin : eLpNorm g (ENNReal.ofReal q) μ ≠ ∞ := hg.eLpNorm_lt_top.ne
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ N) with hN0 | hNpos
  · have : eLpNorm g (ENNReal.ofReal q) μ = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).mp hN0.symm with h0 | h0
      · exact h0
      · exact absurd h0 hfin
    rw [this]; exact bot_le
  have hint : Integrable (fun x => |g x| ^ q) μ := by
    have := hg.integrable_norm_rpow hq0 hqt
    simpa [hqtr] using this
  have hI : ∫ x, |g x| ^ q ∂μ = N ^ q := by
    have h1 := hg.eLpNorm_eq_integral_rpow_norm hq0 hqt
    rw [hqtr] at h1
    have h2 : N = (∫ x, ‖g x‖ ^ q ∂μ) ^ (1 / q) := by
      rw [hN, h1, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x =>
        Real.rpow_nonneg (norm_nonneg _) _) _), one_div]
    rw [h2, ← Real.rpow_mul (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _),
      one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
    simp only [Real.norm_eq_abs]
  have hNq : 0 < N ^ q := Real.rpow_pos_of_pos hNpos _
  have hφm : AEStronglyMeasurable (dualTest q N g) μ := by
    have hgm := hg.aestronglyMeasurable
    change AEStronglyMeasurable (fun x => g x * |g x| ^ (q - 2) / N ^ (q - 1)) μ
    simp only [div_eq_mul_inv]
    exact (hgm.mul (hgm.norm.aemeasurable.pow_const (q - 2)).aestronglyMeasurable).mul
      aestronglyMeasurable_const
  have hφn : eLpNorm (dualTest q N g) (ENNReal.ofReal q') μ = 1 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq'0 hq't hφm, hq'tr]
    have h1 : ∀ x, ‖dualTest q N g x‖ₑ ^ q' = ENNReal.ofReal (|g x| ^ q / N ^ q) := by
      intro x
      rw [← abs_dualTest_rpow hq hq' hqq hNpos g x, ← ENNReal.ofReal_rpow_of_nonneg
        (abs_nonneg _) hq'.le, Real.enorm_eq_ofReal_abs]
    simp_rw [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (Filter.Eventually.of_forall fun x => div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hNq.le),
      integral_div, hI, div_self hNq.ne', ENNReal.ofReal_one, ENNReal.one_rpow]
  have hφmem : MemLp (dualTest q N g) (ENNReal.ofReal q') μ := by
    rw [memLp_iff, hφn]
    exact ENNReal.one_lt_top
  have key := h _ hφmem hφn.le (fun x hx => dualTest_zero hx)
  have hint2 : ∫ x, dualTest q N g x * g x ∂μ = N := by
    simp_rw [dualTest_mul hq]
    rw [integral_div, hI, ← Real.rpow_sub hNpos, show q - (q - 1) = 1 by ring, Real.rpow_one]
  rw [hint2] at key
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal key

end IsotropicDrift.UpdateOverlapDual

end
