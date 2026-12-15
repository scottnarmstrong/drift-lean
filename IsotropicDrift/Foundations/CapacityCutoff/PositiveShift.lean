/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Positive shifts in logarithmic estimates

The zero-trace normalization for a shift of a function with trace one is
`(h + ε) / (1 + ε)`. Exponentiating its centered logarithmic bounds before taking
the limit retains the positive lower bound.
-/

public section

namespace IsotropicDrift.Foundations.CapacityCutoff

open MeasureTheory
open Filter
open scoped Topology

/-- Uniform centered bounds for positive normalized shifts pass to the unshifted function.
It suffices to test countably many shifts, so the exceptional sets may depend on the shift. -/
theorem ae_log_abs_le_of_normalized_shifts {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : α → ℝ} {X : ℝ}
    (h₀ : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hshift : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ x ∂μ, |Real.log ((h x + ε) / (1 + ε))| ≤ X) :
    ∀ᵐ x ∂μ, 0 < h x ∧ |Real.log (h x)| ≤ X := by
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by
    dsimp [e]
    positivity
  have he₀ : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq : ∀ᵐ x ∂μ, ∀ n, |Real.log ((h x + e n) / (1 + e n))| ≤ X :=
    ae_all_iff.mpr fun n => hshift (e n) (he n)
  filter_upwards [h₀, hseq] with x hx hs
  have ht : Tendsto (fun n => (h x + e n) / (1 + e n)) atTop (𝓝 (h x)) := by
    have hn := (tendsto_const_nhds (x := h x)).add he₀
    have hd := (tendsto_const_nhds (x := (1 : ℝ))).add he₀
    have hh := hn.div hd (by simp)
    change Tendsto (fun n => (h x + e n) / (1 + e n)) atTop
      (𝓝 ((h x + 0) / (1 + 0))) at hh
    simpa only [add_zero, div_one] using hh
  have hpos (n : ℕ) : 0 < (h x + e n) / (1 + e n) :=
    div_pos (add_pos_of_nonneg_of_pos hx (he n)) (add_pos zero_lt_one (he n))
  have hl : Real.exp (-X) ≤ h x :=
    ge_of_tendsto' ht fun n => (Real.le_log_iff_exp_le (hpos n)).mp (abs_le.mp (hs n)).1
  have hu : h x ≤ Real.exp X :=
    le_of_tendsto' ht fun n => (Real.log_le_iff_le_exp (hpos n)).mp (abs_le.mp (hs n)).2
  have hp := (Real.exp_pos (-X)).trans_le hl
  exact ⟨hp, abs_le.mpr ⟨(Real.le_log_iff_exp_le hp).mpr hl, (Real.log_le_iff_le_exp hp).mpr hu⟩⟩

/-- The multiplicative form of a uniform positive-shift Harnack comparison passes to zero
shift, including when the lower value vanishes. -/
theorem le_mul_of_forall_positive_shift {u v C : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → u + ε ≤ C * (v + ε)) :
    u ≤ C * v := by
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu := (tendsto_const_nhds (x := u)).add he
  have hv := (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := v)).add he)
  simpa only [add_zero] using le_of_tendsto_of_tendsto' hu hv
    (fun n => h (e n) (by dsimp [e]; positivity))

end IsotropicDrift.Foundations.CapacityCutoff
