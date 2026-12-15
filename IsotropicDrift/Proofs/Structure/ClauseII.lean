/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The minimal scales as real random variables (Section 15, Section 3)

`p.cover` produces the minimal scales with values in `[R₀, ∞]`; `t.structure` asks for real random
variables `1 ≤ Xbd ≤ X`. Almost surely the scales are finite, because their tails tend to zero, and
the real versions satisfy the same tail bounds and the same threshold conditions at `3^m`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction.StructureInternal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem measure_top_eq_zero {Xs : Ω → ℝ≥0∞} {C e : ℝ} (he : 0 < e)
    (htail : ∀ R : ℝ, 1 ≤ R → P {ω | ENNReal.ofReal R < Xs ω} ≤ ENNReal.ofReal (C * R ^ (-e))) :
    P {ω | Xs ω = ⊤} = 0 := by
  have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal (C * R ^ (-e))) atTop (𝓝 0) := by
    have h : Tendsto (fun R : ℝ => C * R ^ (-e)) atTop (𝓝 (C * 0)) :=
      (tendsto_rpow_neg_atTop he).const_mul C
    rw [mul_zero] at h
    simpa using ENNReal.tendsto_ofReal h
  refine le_antisymm ?_ bot_le
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  refine le_trans (measure_mono fun ω hω => ?_) (htail R hR)
  simp only [mem_ofPred_eq] at hω ⊢
  rw [hω]
  exact ENNReal.ofReal_lt_top

/-- The real versions of the minimal scales. -/
theorem real_scales {R₀ c C e : ℝ} {d : ℕ} (hR₀ : 1 ≤ R₀) (he : 0 < e) (hed : e = 10 ^ 4 * d)
    {Xbd Xs : Ω → ℝ≥0∞} (hXbd : Measurable Xbd) (hXs : Measurable Xs)
    (hle : ∀ ω, ENNReal.ofReal R₀ ≤ Xbd ω ∧ Xbd ω ≤ Xs ω)
    (htail : ∀ R : ℝ, 1 ≤ R →
      P {ω | ENNReal.ofReal R < Xbd ω} ≤ ENNReal.ofReal (C * Real.exp (-c * Real.log R ^ 2)) ∧
      P {ω | ENNReal.ofReal R < Xs ω} ≤ ENNReal.ofReal (C * R ^ (-((10 : ℝ) ^ 4 * d))))
    (Pii Piii : ℕ → Ω → Prop)
    (hP : ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
      (Xbd ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) → Pii m ω) ∧
      (Xs ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) → Piii m ω)) :
    ∃ Xbd' X' : Ω → ℝ, Measurable Xbd' ∧ Measurable X' ∧ (∀ ω, 1 ≤ Xbd' ω ∧ Xbd' ω ≤ X' ω) ∧
      (∀ R : ℝ, 1 ≤ R →
        P {ω | R < Xbd' ω} ≤ ENNReal.ofReal (C * Real.exp (-c * Real.log R ^ 2)) ∧
        P {ω | R < X' ω} ≤ ENNReal.ofReal (C * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → Xbd' ω ≤ (3 : ℝ) ^ m → Pii m ω) ∧
      (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → X' ω ≤ (3 : ℝ) ^ m → Piii m ω) := by
  subst hed
  have hfin : ∀ᵐ ω ∂P, Xs ω ≠ ⊤ := by
    have h0 := measure_top_eq_zero (P := P) (Xs := Xs) (C := C) he fun R hR => (htail R hR).2
    exact ae_iff.mpr (by simpa using h0)
  refine ⟨fun ω => max 1 (Xbd ω).toReal,
    fun ω => max (max 1 (Xbd ω).toReal) (Xs ω).toReal,
    measurable_const.max hXbd.ennreal_toReal,
    (measurable_const.max hXbd.ennreal_toReal).max hXs.ennreal_toReal,
    fun ω => ⟨le_max_left _ _, le_max_left _ _⟩, ?_, ?_, ?_⟩
  · intro R hR
    have h1 : {ω | R < max 1 (Xbd ω).toReal} ⊆ {ω | ENNReal.ofReal R < Xbd ω} := by
      intro ω hω
      simp only [mem_ofPred_eq, lt_max_iff] at hω ⊢
      rcases hω with h | h
      · exact absurd h (not_lt.mpr hR)
      · have hne : Xbd ω ≠ ⊤ := fun ht => by rw [ht] at h; simp at h; linarith only [h, hR]
        exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith only [hR]) hne).2 h
    refine ⟨(measure_mono h1).trans (htail R hR).1, ?_⟩
    have h2 : {ω | R < max (max 1 (Xbd ω).toReal) (Xs ω).toReal} ⊆
        {ω | ENNReal.ofReal R < Xs ω} := by
      intro ω hω
      simp only [mem_ofPred_eq, lt_max_iff] at hω ⊢
      rcases hω with (h | h) | h
      · exact absurd h (not_lt.mpr hR)
      · have hne : Xbd ω ≠ ⊤ := fun ht => by rw [ht] at h; simp at h; linarith only [h, hR]
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_iff_lt_toReal (by linarith only [hR]) hne).2 h)
          (hle ω).2
      · have hne : Xs ω ≠ ⊤ := fun ht => by rw [ht] at h; simp at h; linarith only [h, hR]
        exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith only [hR]) hne).2 h
    exact (measure_mono h2).trans (htail R hR).2
  · filter_upwards [hP, hfin] with ω hω hne m hm h
    refine (hω m hm).1 ?_
    have hbd : Xbd ω ≠ ⊤ := ne_top_of_le_ne_top hne (hle ω).2
    have h1 : (1 : ℝ) ≤ (Xbd ω).toReal :=
      hR₀.trans ((ENNReal.ofReal_le_iff_le_toReal hbd).1 (hle ω).1)
    rw [max_eq_right h1] at h
    exact (ENNReal.le_ofReal_iff_toReal_le hbd (by positivity)).2 h
  · filter_upwards [hP, hfin] with ω hω hne m hm h
    refine (hω m hm).2 ?_
    have hbd : Xbd ω ≠ ⊤ := ne_top_of_le_ne_top hne (hle ω).2
    have h1 : (1 : ℝ) ≤ (Xbd ω).toReal :=
      hR₀.trans ((ENNReal.ofReal_le_iff_le_toReal hbd).1 (hle ω).1)
    have h2 : (Xbd ω).toReal ≤ (Xs ω).toReal := ENNReal.toReal_mono hne (hle ω).2
    rw [max_eq_right h1, max_eq_right h2] at h
    exact (ENNReal.le_ofReal_iff_toReal_le hne (by positivity)).2 h

end IsotropicDrift.Construction.StructureInternal

end
