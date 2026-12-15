/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The choice of exponents in Moser's iteration (Section 9)

For `κ > 1`, `Θ > 0`, `α > 0` there is `α' ∈ {α, ακ^{-1/2}}` such that no `t_j = α' κ^j/Θ`
(`j ∈ ℕ`) lies in `(κ^{-1/4}, κ^{1/4})`, i.e. `log(α'/Θ)` has distance at least `¼ log κ` from
`(log κ) ℤ`. Then `|t - 1| ≥ c_κ := min{1 - κ^{-1/4}, κ^{1/4} - 1}` for all such `t`.
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

open Real

/-- The gap `c_κ = min{1 - κ^{-1/4}, κ^{1/4} - 1}`. -/
@[expose] noncomputable def exponentGap (κ : ℝ) : ℝ :=
  min (1 - κ ^ (-(1 / 4 : ℝ))) (κ ^ (1 / 4 : ℝ) - 1)

theorem exponentGap_pos {κ : ℝ} (hκ : 1 < κ) : 0 < exponentGap κ := by
  unfold exponentGap
  refine lt_min ?_ ?_
  · have : κ ^ (-(1 / 4 : ℝ)) < κ ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hκ (by norm_num)
    rw [Real.rpow_zero] at this; linarith
  · have : κ ^ (0 : ℝ) < κ ^ (1 / 4 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hκ (by norm_num)
    rw [Real.rpow_zero] at this; linarith

/-- A number outside `(κ^{-1/4}, κ^{1/4})` is at distance at least `c_κ` from `1`. -/
theorem exponentGap_le_abs_sub_one {κ t : ℝ}
    (ht : t ≤ κ ^ (-(1 / 4 : ℝ)) ∨ κ ^ (1 / 4 : ℝ) ≤ t) : exponentGap κ ≤ |t - 1| := by
  rcases ht with h | h
  · have : 1 - κ ^ (-(1 / 4 : ℝ)) ≤ 1 - t := by linarith
    refine (min_le_left _ _).trans (this.trans ?_)
    rw [abs_sub_comm]; exact le_abs_self _
  · exact (min_le_right _ _).trans ((by linarith : κ ^ (1 / 4 : ℝ) - 1 ≤ t - 1).trans (le_abs_self _))

/-- The exponent witness: one of `α`, `ακ^{-1/2}` keeps every `α'κ^j/Θ` out of
`(κ^{-1/4}, κ^{1/4})`. -/
theorem exists_exponent_witness {κ Θ α : ℝ} (hκ : 1 < κ) (hΘ : 0 < Θ) (hα : 0 < α) :
    ∃ α' : ℝ, (α' = α ∨ α' = α * κ ^ (-(1 / 2 : ℝ))) ∧ ∀ j : ℕ,
      α' * κ ^ j / Θ ≤ κ ^ (-(1 / 4 : ℝ)) ∨ κ ^ (1 / 4 : ℝ) ≤ α' * κ ^ j / Θ := by
  have hκ0 : 0 < κ := by linarith
  have hL : 0 < Real.log κ := Real.log_pos hκ
  set x := Real.log (α / Θ) / Real.log κ with hx
  have hκx : κ ^ x = α / Θ := by
    rw [Real.rpow_def_of_pos hκ0, hx, mul_div_cancel₀ _ hL.ne', Real.exp_log (div_pos hα hΘ)]
  have hterm : ∀ (y : ℝ) (j : ℕ), κ ^ (x + y + j) = κ ^ x * κ ^ y * κ ^ j := fun y j => by
    rw [Real.rpow_add hκ0, Real.rpow_add hκ0, Real.rpow_natCast]
  have hle : ∀ y : ℝ, κ ^ y ≤ κ ^ (-(1 / 4 : ℝ)) ↔ y ≤ -(1 / 4) := fun y =>
    Real.rpow_le_rpow_left_iff hκ
  have hge : ∀ y : ℝ, κ ^ (1 / 4 : ℝ) ≤ κ ^ y ↔ 1 / 4 ≤ y := fun y =>
    Real.rpow_le_rpow_left_iff hκ
  by_cases hcase : ∀ j : ℕ, x + j ≤ -(1 / 4) ∨ 1 / 4 ≤ x + j
  · refine ⟨α, Or.inl rfl, fun j => ?_⟩
    have e : α * κ ^ j / Θ = κ ^ (x + 0 + j) := by
      rw [hterm, hκx, Real.rpow_zero]; field_simp
    rw [e]
    rcases hcase j with h | h
    · left; rw [hle]; linarith
    · right; rw [hge]; linarith
  · push Not at hcase
    obtain ⟨j₀, h1, h2⟩ := hcase
    refine ⟨α * κ ^ (-(1 / 2 : ℝ)), Or.inr rfl, fun j => ?_⟩
    have e : α * κ ^ (-(1 / 2 : ℝ)) * κ ^ j / Θ = κ ^ (x + -(1 / 2) + j) := by
      rw [hterm, hκx]; field_simp
    rw [e]
    rcases le_or_gt j j₀ with hj | hj
    · left; rw [hle]
      have : (j : ℝ) ≤ j₀ := by exact_mod_cast hj
      rcases hj.eq_or_lt with h | h
      · subst h; linarith
      · have : (j : ℝ) + 1 ≤ j₀ := by exact_mod_cast h
        linarith
    · right; rw [hge]
      have : (j₀ : ℝ) + 1 ≤ j := by exact_mod_cast hj
      linarith

end IsotropicDrift.Foundations.HarnackTools
