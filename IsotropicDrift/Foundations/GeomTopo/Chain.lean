/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! # Step chains in a set

A `σ`-chain of `n` steps in a set `S` joining `x` to `y` is a sequence `x = f 0, …, f n = y` of
points of `S` with consecutive distances at most `σ`. This is the discrete form of the
"chain of balls `B_{s/2}(x_ν)` with overlapping consecutive balls" of Section 14
(centres at spacing at most `σ`; open balls of radius `σ/2 + ε` around consecutive centres meet).

The basic facts: chains compose, reverse, can be padded with stationary steps, and a segment of
length `L` contained in `S` gives a chain of `⌈L / σ⌉₊` steps.
-/

public section

namespace IsotropicDrift.Foundations

variable {E : Type*} [NormedAddCommGroup E]

/-- `StepChain σ S n x y`: `x` and `y` are joined by a sequence of `n` steps of length at most `σ`
through points of `S`. -/
@[expose] def StepChain (σ : ℝ) (S : Set E) (n : ℕ) (x y : E) : Prop :=
  ∃ f : ℕ → E, f 0 = x ∧ f n = y ∧ (∀ i ≤ n, f i ∈ S) ∧ ∀ i < n, ‖f (i + 1) - f i‖ ≤ σ

namespace StepChain

variable {σ : ℝ} {S : Set E} {n m : ℕ} {x y z : E}

theorem refl (hx : x ∈ S) : StepChain σ S 0 x x := ⟨fun _ => x, rfl, rfl, fun _ _ => hx,
  fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

theorem mem_left (h : StepChain σ S n x y) : x ∈ S := by
  obtain ⟨f, h0, -, hS, -⟩ := h
  exact h0 ▸ hS 0 (Nat.zero_le _)

theorem mem_right (h : StepChain σ S n x y) : y ∈ S := by
  obtain ⟨f, -, hn, hS, -⟩ := h
  exact hn ▸ hS n le_rfl

theorem trans (h₁ : StepChain σ S n x y) (h₂ : StepChain σ S m y z) :
    StepChain σ S (n + m) x z := by
  obtain ⟨f, f0, fn, fS, fd⟩ := h₁
  obtain ⟨g, g0, gm, gS, gd⟩ := h₂
  refine ⟨fun i => if i ≤ n then f i else g (i - n), by simpa using f0, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : y = z := by simpa [g0] using gm
      simp [fn, this]
    · have : ¬ n + m ≤ n := by omega
      simp [this, gm]
  · intro i hi
    by_cases h : i ≤ n
    · simpa [h] using fS i h
    · simpa [h] using gS _ (by omega)
  · intro i hi
    by_cases h : i + 1 ≤ n
    · have h' : i ≤ n := by omega
      simpa [h, h'] using fd i (by omega)
    · by_cases h' : i = n
      · subst h'
        simpa [g0, fn] using gd 0 (by omega)
      · have h2 : ¬ i ≤ n := by omega
        have e : i + 1 - n = (i - n) + 1 := by omega
        simpa [h, h2, e] using gd (i - n) (by omega)

theorem symm (h : StepChain σ S n x y) : StepChain σ S n y x := by
  obtain ⟨f, f0, fn, fS, fd⟩ := h
  refine ⟨fun i => f (n - i), by simpa using fn, by simpa using f0, ?_, ?_⟩
  · intro i hi
    exact fS _ (Nat.sub_le _ _)
  · intro i hi
    have e : n - i = (n - (i + 1)) + 1 := by omega
    have := fd (n - (i + 1)) (by omega)
    show ‖f (n - (i + 1)) - f (n - i)‖ ≤ σ
    rw [e, ← norm_neg, neg_sub]
    exact this

theorem mono (h : StepChain σ S n x y) (hσ : 0 ≤ σ) (hnm : n ≤ m) : StepChain σ S m x y := by
  obtain ⟨f, f0, fn, fS, fd⟩ := h
  refine ⟨fun i => if i ≤ n then f i else y, by simpa using f0, ?_, ?_, ?_⟩
  · by_cases h : m ≤ n
    · have : m = n := le_antisymm h hnm
      subst this
      simpa using fn
    · simp [show ¬ m ≤ n from h]
  · intro i hi
    by_cases h : i ≤ n
    · simpa [h] using fS i h
    · simpa [h] using fn ▸ fS n le_rfl
  · intro i hi
    by_cases h : i + 1 ≤ n
    · have h' : i ≤ n := by omega
      simpa [h, h'] using fd i (by omega)
    · by_cases h' : i = n
      · subst h'
        simpa [fn] using hσ
      · have h2 : ¬ i ≤ n := by omega
        simpa [h, h2] using hσ

theorem mono_step {σ' : ℝ} (h : StepChain σ S n x y) (hσ : σ ≤ σ') : StepChain σ' S n x y := by
  obtain ⟨f, f0, fn, fS, fd⟩ := h
  exact ⟨f, f0, fn, fS, fun i hi => (fd i hi).trans hσ⟩

/-- A segment contained in `S` of length at most `L` is crossed in `⌈L / σ⌉₊` steps. -/
theorem of_segment [NormedSpace ℝ E] (hσ : 0 < σ) {L : ℝ} (hxy : ‖y - x‖ ≤ L)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + t • (y - x) ∈ S) :
    StepChain σ S ⌈L / σ⌉₊ x y := by
  set N := ⌈L / σ⌉₊ with hN
  by_cases hN0 : N = 0
  · have hL : L / σ ≤ 0 := by simpa [hN, Nat.ceil_eq_zero] using hN0
    have hL' : L ≤ 0 := by
      have := (div_le_iff₀ hσ).mp hL
      linarith
    have hyx : y = x := by
      have : ‖y - x‖ = 0 := le_antisymm (hxy.trans hL') (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    rw [hN0, hyx]
    exact refl (by simpa using hseg 0 le_rfl zero_le_one)
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have hLN : L / σ ≤ N := Nat.le_ceil _
    have hstep : ‖y - x‖ / N ≤ σ := by
      rw [div_le_iff₀ hNpos]
      have := (div_le_iff₀ hσ).mp hLN
      linarith
    refine ⟨fun i => x + ((i : ℝ) / N) • (y - x), by simp, ?_, ?_, ?_⟩
    · simp [div_self hNpos.ne']
    · intro i hi
      apply hseg
      · positivity
      · rw [div_le_one hNpos]; exact_mod_cast hi
    · intro i _
      have : x + (((i + 1 : ℕ) : ℝ) / N) • (y - x) - (x + ((i : ℝ) / N) • (y - x))
          = (1 / (N : ℝ)) • (y - x) := by
        push_cast
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1
        ring
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc 1 / (N : ℝ) * ‖y - x‖ = ‖y - x‖ / N := by ring
        _ ≤ σ := hstep

end StepChain

/-- Open balls of radius `ρ` about two points at distance less than `2ρ` meet (at the midpoint). -/
theorem ball_inter_nonempty_of_dist_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {ρ : ℝ} (h : ‖y - x‖ < 2 * ρ) :
    (Metric.ball x ρ ∩ Metric.ball y ρ).Nonempty := by
  refine ⟨x + (1 / 2 : ℝ) • (y - x), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    norm_num
    linarith
  · rw [Metric.mem_ball, dist_eq_norm]
    have : x + (1 / 2 : ℝ) • (y - x) - y = -((1 / 2 : ℝ) • (y - x)) := by
      module
    rw [this, norm_neg, norm_smul]
    norm_num
    linarith

end IsotropicDrift.Foundations
