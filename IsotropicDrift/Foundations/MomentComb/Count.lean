/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting visits and marked cells by generation -/

public section

open Finset

namespace IsotropicDrift.Foundations.MomentComb

private theorem sum_marks_le {U V : Type*} [DecidableEq U] [DecidableEq V]
    (Q : Finset U) (B : Finset V) (M : U → Finset V) (K : ℕ)
    (hM : ∀ u ∈ Q, M u ⊆ B) (hK : ∀ v ∈ B, (Q.filter fun u => v ∈ M u).card ≤ K) :
    ∑ u ∈ Q, (M u).card ≤ K * B.card := by
  classical
  calc
    _ = ∑ u ∈ Q, ∑ v ∈ B, if v ∈ M u then 1 else 0 := by
      apply sum_congr rfl
      intro u hu
      rw [← sum_filter]
      have he : B.filter (fun v => v ∈ M u) = M u := by
        ext v
        exact mem_filter.trans ⟨And.right, fun hv => ⟨hM u hu hv, hv⟩⟩
      rw [he]
      simp
    _ = ∑ v ∈ B, (Q.filter fun u => v ∈ M u).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v hv
      rw [← sum_filter]
      simp
    _ ≤ ∑ _v ∈ B, K := sum_le_sum hK
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem dense_charge {d L m : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hdense : (L : ℝ) / (100 * Real.sqrt d) < m) :
    (2 : ℝ) + 6 * d * L ≤ 700 * (d : ℝ) ^ (3 / 2 : ℝ) * m := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : (1 : ℝ) ≤ Real.sqrt d := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd'
  have hpos : (0 : ℝ) < 100 * Real.sqrt d := by positivity
  have h := (div_lt_iff₀ hpos).mp hdense
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hm : 1 ≤ m := by
    by_contra! hzero
    have : m = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at h
    linarith only [h, hL']
  have hscale : (1 : ℝ) ≤ d * Real.sqrt d * m :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd' hs) (by exact_mod_cast hm)
  have hm6 := mul_le_mul_of_nonneg_left h.le (show (0 : ℝ) ≤ 6 * d by positivity)
  have hr : (d : ℝ) ^ (3 / 2 : ℝ) = d * Real.sqrt d := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hr]
  linarith only [hm6, hscale]

/-- The visit count in Section 14 (e.mom.count).
`Q` gives the cubes at each level and `B h` the marked cells touching their windows.
`M h u` contains the marks touching `4U`, and `hincidence` is the bound of `5^d`
windows per mark. `vis h u` counts the cells of the two legs with multiplicity.
`hchildren` counts each distinct child at least once. `extra` counts the exceptional
single-cell legs started at the anchor or observation, at most two per level.
`hsparse` is the two-leg length from the coordinate projections of the fills,
and `hdense` is the length from the coordinate box of the two full walks. -/
theorem comparison_count {U V : Type*} [DecidableEq U] [DecidableEq V]
    (d I : ℕ) (Q : ℕ → Finset U) (B : ℕ → Finset V) (M : ℕ → U → Finset V)
    (sparse : ℕ → U → Prop) (L vis extra : ℕ → U → ℕ) (hd : 1 ≤ d)
    (htop : (Q I).card = 1)
    (hchildren : ∀ h < I, (Q h).card ≤ ∑ u ∈ Q (h + 1), vis h u)
    (hM : ∀ h < I, ∀ u ∈ Q (h + 1), M h u ⊆ B h)
    (hincidence : ∀ h < I, ∀ v ∈ B h, ((Q (h + 1)).filter fun u => v ∈ M h u).card ≤ 5 ^ d)
    (hextra : ∀ h < I, ∑ u ∈ Q (h + 1), extra h u ≤ 2)
    (hsparse : ∀ h < I, ∀ u ∈ Q (h + 1), sparse h u →
      vis h u ≤ 6 * d * (M h u).card + extra h u)
    (hdense : ∀ h < I, ∀ u ∈ Q (h + 1), ¬sparse h u →
      1 ≤ L h u ∧ (L h u : ℝ) / (100 * Real.sqrt d) < (M h u).card ∧
        vis h u ≤ 2 + 6 * d * L h u) :
    (∑ i ∈ range (I + 1), (Q i).card) ≤ 1 + ∑ h ∈ range I, ∑ u ∈ Q (h + 1), vis h u ∧
      (∑ h ∈ range I, ∑ u ∈ Q (h + 1), (vis h u : ℝ)) ≤
        2 * I + (700 * (d : ℝ) ^ (3 / 2 : ℝ) * 5 ^ d) * ∑ h ∈ range I, ((B h).card : ℝ) := by
  classical
  constructor
  · rw [sum_range_succ, htop, add_comm]
    refine Nat.add_le_add_left (sum_le_sum fun h hh => hchildren h (mem_range.mp hh)) 1
  let C : ℝ := 700 * (d : ℝ) ^ (3 / 2 : ℝ)
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hCd : 6 * (d : ℝ) ≤ C := by
    dsimp only [C]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hs : (1 : ℝ) ≤ Real.sqrt d := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd'
    have h := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ d by positivity)
    linarith only [h, hd']
  have hlevel (h : ℕ) (hh : h < I) :
      ∑ u ∈ Q (h + 1), (vis h u : ℝ) ≤ (2 : ℝ) + (C * 5 ^ d) * (B h).card := by
    have hver (u : U) (hu : u ∈ Q (h + 1)) :
        (vis h u : ℝ) ≤ C * (M h u).card + extra h u := by
      by_cases hs : sparse h u
      · have hp : (vis h u : ℝ) ≤ 6 * d * (M h u).card + extra h u := by
          exact_mod_cast hsparse h hh u hu hs
        exact hp.trans (add_le_add (mul_le_mul_of_nonneg_right hCd (by positivity)) le_rfl)
      · obtain ⟨hl, hm, hv⟩ := hdense h hh u hu hs
        have hp : (vis h u : ℝ) ≤ 2 + 6 * d * L h u := by exact_mod_cast hv
        exact hp.trans ((dense_charge hd hl hm).trans (le_add_of_nonneg_right (by positivity)))
    have hm : (∑ u ∈ Q (h + 1), ((M h u).card : ℝ)) ≤ 5 ^ d * (B h).card := by
      exact_mod_cast sum_marks_le (Q (h + 1)) (B h) (M h) (5 ^ d)
        (hM h hh) (hincidence h hh)
    have he : (∑ u ∈ Q (h + 1), (extra h u : ℝ)) ≤ 2 := by exact_mod_cast hextra h hh
    calc
      _ ≤ ∑ u ∈ Q (h + 1), (C * (M h u).card + extra h u) := sum_le_sum hver
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, mul_assoc]
        linarith only [he, mul_le_mul_of_nonneg_left hm hC0]
  calc
    _ ≤ ∑ h ∈ range I, ((2 : ℝ) + (C * 5 ^ d) * (B h).card) :=
      sum_le_sum fun h hh => hlevel h (mem_range.mp hh)
    _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp [C, mul_comm (I : ℝ) 2]

end IsotropicDrift.Foundations.MomentComb

end
