/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Set.Finite.Lemmas

/-! # A free interval between finitely many short intervals

If `n` closed intervals `Icc (t j) (t j + ℓ j)` lie in `[α, β]` (or not), then `[α, β]` contains
an open interval of length at least `(β - α - ∑ ℓ j) / (n + 1)` disjoint from all of them.
This is the pigeonhole step of Section 14 ("`[1.55R, 1.90R]` contains an open interval
of width `w ≥ .33R / (1 + m)` disjoint from them").

Proof by induction on `n`, removing the interval with the smallest left endpoint: the gap left
of it is free; the rest is handled by induction on `[max α (t + ℓ), β]`.
-/

public section

open Set

namespace IsotropicDrift.Foundations

/-- **Gap lemma.** Among the intervals `Icc (t j) (t j + ℓ j)`, `j ∈ S`, `|S| = n`, with `ℓ ≥ 0`,
the segment `[α, β]` contains an open interval `Ioo u v` of length `≥ (β - α - ∑ ℓ) / (n + 1)`
disjoint from all of them. -/
theorem exists_gap {J : Type*} [DecidableEq J] (t ℓ : J → ℝ) (hℓ : ∀ j, 0 ≤ ℓ j) :
    ∀ (n : ℕ) (S : Finset J), S.card = n → ∀ α β : ℝ, α ≤ β →
      ∃ u v : ℝ, α ≤ u ∧ u ≤ v ∧ v ≤ β ∧
        (β - α - ∑ j ∈ S, ℓ j) / ((n : ℝ) + 1) ≤ v - u ∧
        ∀ j ∈ S, Disjoint (Ioo u v) (Icc (t j) (t j + ℓ j)) := by
  intro n
  induction n with
  | zero =>
    intro S hS α β hαβ
    have : S = ∅ := Finset.card_eq_zero.mp hS
    subst this
    exact ⟨α, β, le_rfl, hαβ, le_rfl, by simp, by simp⟩
  | succ n ih =>
    intro S hS α β hαβ
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0, hmin⟩ := Set.exists_min_image (↑S) t S.finite_toSet (Finset.coe_nonempty.mpr hne)
    have hj0 : j0 ∈ S := hj0
    have hmin : ∀ j ∈ S, t j0 ≤ t j := hmin
    have hS' : (S.erase j0).card = n := by rw [Finset.card_erase_of_mem hj0]; omega
    have hsum : ℓ j0 + ∑ j ∈ S.erase j0, ℓ j = ∑ j ∈ S, ℓ j := Finset.add_sum_erase S ℓ hj0
    have hSp : 0 ≤ ∑ j ∈ S.erase j0, ℓ j := Finset.sum_nonneg fun j _ => hℓ j
    have hℓ0 := hℓ j0
    set a := t j0 with ha
    set Sp := ∑ j ∈ S.erase j0, ℓ j with hSpdef
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    by_cases hT : β - α - ∑ j ∈ S, ℓ j ≤ 0
    · refine ⟨α, α, le_rfl, le_rfl, hαβ, ?_, fun j _ => by simp⟩
      rw [sub_self]
      exact div_nonpos_of_nonpos_of_nonneg hT (by positivity)
    push Not at hT
    set T := β - α - ∑ j ∈ S, ℓ j with hTdef
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have hn1' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    -- the left gap `(α, max α (min a β))` is disjoint from all intervals
    have left : ∀ v : ℝ, v ≤ a → ∀ j ∈ S, Disjoint (Ioo α v) (Icc (t j) (t j + ℓ j)) := by
      intro v hv j hj
      rw [Set.disjoint_left]
      intro x hx hx'
      have := hmin j hj
      linarith [hx.2, hx'.1]
    -- right gap by induction
    have right : ∀ α' : ℝ, a + ℓ j0 ≤ α' → α' ≤ β → ∃ u v : ℝ, α' ≤ u ∧ u ≤ v ∧ v ≤ β ∧
        (β - α' - Sp) / ((n : ℝ) + 1) ≤ v - u ∧ ∀ j ∈ S, Disjoint (Ioo u v) (Icc (t j) (t j + ℓ j)) := by
      intro α' h1 h2
      obtain ⟨u, v, hu, huv, hv, hlen, hd⟩ := ih (S.erase j0) hS' α' β h2
      refine ⟨u, v, hu, huv, hv, hlen, fun j hj => ?_⟩
      by_cases hjj : j = j0
      · subst hjj
        rw [Set.disjoint_left]
        intro x hx hx'
        linarith [hx.1, hx'.2]
      · exact hd j (Finset.mem_erase.mpr ⟨hjj, hj⟩)
    by_cases hα : α ≤ a
    · by_cases hb : a ≤ β
      · by_cases hc : a + ℓ j0 ≤ β
        · by_cases hA : T / ((n : ℝ) + 1 + 1) ≤ a - α
          · exact ⟨α, a, le_rfl, hα, hb, by linarith, left a le_rfl⟩
          · push Not at hA
            obtain ⟨u, v, hu, huv, hv, hlen, hd⟩ := right (a + ℓ j0) le_rfl hc
            refine ⟨u, v, by linarith, huv, hv, ?_, hd⟩
            refine le_trans ?_ hlen
            rw [div_le_div_iff₀ hn1 hn1']
            have : T = (β - (a + ℓ j0) - Sp) + (a - α) := by
              rw [hTdef]; linarith
            rw [lt_div_iff₀ hn1] at hA
            nlinarith
        · push Not at hc
          refine ⟨α, a, le_rfl, hα, hb, ?_, left a le_rfl⟩
          have : T ≤ a - α := by linarith
          have : T / ((n : ℝ) + 1 + 1) ≤ T := div_le_self hT.le (by linarith)
          linarith
      · push Not at hb
        refine ⟨α, β, le_rfl, hαβ, le_rfl, ?_, left β hb.le⟩
        have : T ≤ β - α := by linarith
        have : T / ((n : ℝ) + 1 + 1) ≤ T := div_le_self hT.le (by linarith)
        linarith
    · push Not at hα
      have hcb : a + ℓ j0 ≤ β := by
        by_contra hcb
        push Not at hcb
        linarith
      obtain ⟨u, v, hu, huv, hv, hlen, hd⟩ := right (max α (a + ℓ j0)) (le_max_right _ _)
        (max_le hαβ hcb)
      refine ⟨u, v, (le_max_left _ _).trans hu, huv, hv, ?_, hd⟩
      refine le_trans ?_ hlen
      have hX : T ≤ β - max α (a + ℓ j0) - Sp := by
        rcases le_total α (a + ℓ j0) with h | h
        · rw [max_eq_right h, hTdef]; linarith
        · rw [max_eq_left h, hTdef]; linarith
      calc T / ((n : ℝ) + 1 + 1) ≤ T / ((n : ℝ) + 1) :=
            div_le_div_of_nonneg_left hT.le hn1' (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_right hX hn1'.le

end IsotropicDrift.Foundations
