/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Essential supremum from `L^q` bounds

If `∫ g^{q_j} ≤ L^{q_j}` for exponents `q_j → ∞` and `L < ∞`, then `g ≤ L` almost everywhere.
(Used at the end of Moser's iteration, Section 9.)
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

open MeasureTheory Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X]

private theorem measure_gt_eq_zero (ν : Measure X) {g : X → ℝ≥0∞} (hg : AEMeasurable g ν)
    {L L' : ℝ≥0∞} (hL : L ≠ ⊤) (hLL' : L < L') {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    (h : ∀ j, ∫⁻ x, g x ^ q j ∂ν ≤ L ^ q j) : ν {x | L' < g x} = 0 := by
  rcases eq_or_ne L' ⊤ with hL'top | hL'top
  · have : {x | L' < g x} = ∅ := by
      ext x; simp [hL'top]
    rw [this, measure_empty]
  have hL'0 : L' ≠ 0 := (bot_le.trans_lt hLL') |>.ne'
  set r : ℝ := (L / L').toReal with hr
  have hLL'lt : L / L' < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl hL'0) (Or.inl hL'top), one_mul]; exact hLL'
  have hr1 : r < 1 := by
    rw [hr]; exact (ENNReal.toReal_lt_toReal (ENNReal.div_lt_top hL hL'0 |>.ne) ENNReal.one_ne_top).mpr
      hLL'lt |>.trans_eq ENNReal.toReal_one
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hlim : Tendsto (fun j => ENNReal.ofReal (r ^ q j)) atTop (𝓝 0) := by
    have := (tendsto_rpow_atTop_of_base_lt_one r (by linarith) hr1).comp hq
    simpa using ENNReal.tendsto_ofReal this
  refine le_antisymm (ge_of_tendsto hlim ((hq.eventually_ge_atTop 0).mono fun j hj => ?_))
    bot_le
  have hmk := mul_meas_ge_le_lintegral₀ (μ := ν) (hg.pow_const (q j)) (L' ^ q j)
  have hsub : {x | L' < g x} ⊆ {x | L' ^ q j ≤ g x ^ q j} := fun x hx =>
    ENNReal.rpow_le_rpow (le_of_lt hx) hj
  have hpos : L' ^ q j ≠ 0 := by
    rcases hj.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hL'0) hL'top).ne'
  have hne : L' ^ q j ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hj hL'top
  have h1 : ν {x | L' < g x} * L' ^ q j ≤ L ^ q j := by
    rw [mul_comm]; exact (mul_le_mul_right (measure_mono hsub) _).trans (hmk.trans (h j))
  have h2 : ν {x | L' < g x} ≤ L ^ q j / L' ^ q j := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hne)]; exact h1
  refine h2.trans_eq ?_
  rw [← ENNReal.div_rpow_of_nonneg _ _ hj, ← ENNReal.ofReal_toReal (ENNReal.div_lt_top hL hL'0).ne,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hj]

/-- If `∫ g^{q_j} ≤ L^{q_j}` along exponents `q_j → ∞` and `L < ∞`, then `g ≤ L` a.e. -/
theorem ae_le_of_lintegral_rpow_le (ν : Measure X) {g : X → ℝ≥0∞} (hg : AEMeasurable g ν)
    {L : ℝ≥0∞} (hL : L ≠ ⊤) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    (h : ∀ j, ∫⁻ x, g x ^ q j ∂ν ≤ L ^ q j) : ∀ᵐ x ∂ν, g x ≤ L := by
  have hn : ∀ n : ℕ, ∀ᵐ x ∂ν, g x ≤ L + (n : ℝ≥0∞)⁻¹ := by
    intro n
    have hlt : L < L + (n : ℝ≥0∞)⁻¹ :=
      ENNReal.lt_add_right hL (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
    have := measure_gt_eq_zero ν hg hL hlt hq h
    exact measure_eq_zero_iff_ae_notMem.mp this |>.mono fun x hx => not_lt.mp hx
  filter_upwards [ae_all_iff.mpr hn] with x hx
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨n, hn'⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (by simpa using hε.ne')
  exact (hx n).trans (by gcongr)

end IsotropicDrift.Foundations.HarnackTools
