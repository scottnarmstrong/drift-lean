/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmic cost of a comparison record -/

public section

open Finset

namespace IsotropicDrift.Foundations.MomentComb

private theorem log_three_le : Real.log 3 ≤ 3 / 2 := by
  have hs : Real.sqrt 3 ≤ (7 / 4 : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (3 : ℝ) ≤ (7 / 4 : ℝ) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))
  rw [Real.log_sqrt (by norm_num)] at h
  linarith only [hs, h]

/-- The logarithmic record weight of Section 14 (e.mom.nu).
`Q` contains all the cubes at all levels, so its cardinality is `Σ nᵢ`.
`len` counts visits for each of the two leg slots and `B` is `Σ Bₕ`.
`hvisits` is the second part of e.mom.count with constant `C₁`.
The two groups of first-cell charges in the paper are represented by `rootCharge`
and `denseCharge`. The original first-cell costs are assigned to these groups
by tracing starting occurrences. `hcharge` records that assignment, `hroot` is
the bound for the top and the anchor and observation occurrences, and `hdense`
charges the other occurrences to marked cells, with multiplicity at most `5^d`.
The product on the left is the printed definition of `ν`. -/
theorem comparison_record_weight {U : Type*} (d I : ℕ) (Q : Finset U)
    (len : U → Fin 2 → ℕ) (L : U → ℝ) (r B rootCharge denseCharge : ℝ)
    (hL : ∀ u ∈ Q, 1 ≤ L u) (hlevel : (I : ℝ) ≤ Real.log r) (hr : 1 ≤ r)
    (hvisits : (∑ u ∈ Q, ∑ i, (len u i : ℝ)) ≤
      2 * I + (700 * (d : ℝ) ^ (3 / 2 : ℝ) * 5 ^ d) * B)
    (hcharge : (∑ u ∈ Q, ∑ i, if len u i = 0 then 0 else d * Real.log (3 * L u)) ≤
      rootCharge + denseCharge)
    (hroot : rootCharge ≤ 4 * d * Real.log (3 * r) + 4 * d * I)
    (hdense : denseCharge ≤ 5 ^ d * B) :
    Real.log (1 / (∏ u ∈ Q, ∏ i : Fin 2, if len u i = 0 then (1 / 2 : ℝ)
      else (1 / 2) * ((3 * L u) ^ d)⁻¹ * ((3 : ℝ) ^ (d * len u i))⁻¹)) ≤
      2 * Real.log 2 * Q.card +
        ((d : ℝ) * Real.log 3 * (700 * (d : ℝ) ^ (3 / 2 : ℝ) * 5 ^ d) + 5 ^ d) * B +
        11 * d * Real.log (3 * r) := by
  let w (u : U) (i : Fin 2) : ℝ := if len u i = 0 then 1 / 2
    else (1 / 2) * ((3 * L u) ^ d)⁻¹ * ((3 : ℝ) ^ (d * len u i))⁻¹
  let f (u : U) (i : Fin 2) : ℝ := if len u i = 0 then 0 else d * Real.log (3 * L u)
  have hw (u : U) (hu : u ∈ Q) (i : Fin 2) : 0 < w u i := by
    have hl := hL u hu
    dsimp only [w]
    split <;> positivity
  have hlog (u : U) (hu : u ∈ Q) (i : Fin 2) :
      -Real.log (w u i) = Real.log 2 + ((d : ℝ) * Real.log 3) * len u i + f u i := by
    have hl : 0 < 3 * L u := by have := hL u hu; positivity
    by_cases hz : len u i = 0
    · simp only [w, f, hz, ite_true, Nat.cast_zero, mul_zero, add_zero, one_div,
        Real.log_inv, neg_neg]
    · simp only [w, f, hz, ite_false, one_div]
      rw [Real.log_mul (mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero _ hl.ne')))
        (inv_ne_zero (pow_ne_zero _ (by norm_num))),
        Real.log_mul (by norm_num) (inv_ne_zero (pow_ne_zero _ hl.ne')),
        Real.log_inv, Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow, Nat.cast_mul]
      ring
  have hsum : Real.log (1 / (∏ u ∈ Q, ∏ i, w u i)) =
      2 * Real.log 2 * Q.card + ((d : ℝ) * Real.log 3) * (∑ u ∈ Q, ∑ i, (len u i : ℝ)) +
        ∑ u ∈ Q, ∑ i, f u i := by
    rw [one_div, Real.log_inv, Real.log_prod fun u hu =>
      (prod_pos fun i _ => hw u hu i).ne', ← sum_neg_distrib]
    have he : ∀ u ∈ Q, -Real.log (∏ i, w u i) =
        2 * Real.log 2 + (d * Real.log 3) * (∑ i, (len u i : ℝ)) + ∑ i, f u i := by
      intro u hu
      rw [Real.log_prod fun i _ => (hw u hu i).ne', ← sum_neg_distrib]
      simp_rw [hlog u hu, sum_add_distrib, ← mul_sum]
      simp [nsmul_eq_mul]
    rw [sum_congr rfl he, sum_add_distrib, sum_add_distrib,
      sum_const, nsmul_eq_mul]
    simp only [mul_sum]
    ring
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hv := mul_le_mul_of_nonneg_left hvisits
    (mul_nonneg (Nat.cast_nonneg d) hlog3)
  have hlogr : Real.log r ≤ Real.log (3 * r) := by
    rw [Real.log_mul (by norm_num) (by linarith only [hr] : r ≠ 0)]
    linarith only [hlog3]
  have hdI := mul_le_mul_of_nonneg_left (hlevel.trans hlogr)
    (Nat.cast_nonneg (α := ℝ) d)
  have h3I := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left log_three_le (Nat.cast_nonneg (α := ℝ) d))
    (Nat.cast_nonneg (α := ℝ) I)
  change Real.log (1 / (∏ u ∈ Q, ∏ i, w u i)) ≤ _
  rw [hsum]
  change (∑ u ∈ Q, ∑ i, f u i) ≤ rootCharge + denseCharge at hcharge
  linarith only [hv, hcharge, hroot, hdense, hdI, h3I]

end IsotropicDrift.Foundations.MomentComb

end
