/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Scale recursion

Index zero corresponds to the paper's index minus two.
-/

public section

namespace IsotropicDrift.Scales

@[expose] noncomputable def exponent (τ : ℝ) (m₀ : ℕ) : ℕ → ℕ
  | 0 => m₀
  | n + 1 => ⌈(1 + τ / 2) * (exponent τ m₀ n : ℝ)⌉₊

@[expose] noncomputable def radius (τ : ℝ) (m₀ n : ℕ) : ℝ :=
  3 ^ exponent τ m₀ n

@[expose] noncomputable def scaleRatio (τ : ℝ) (m₀ n : ℕ) : ℝ :=
  3 ^ (exponent τ m₀ (n + 1) - exponent τ m₀ n)

variable {τ : ℝ} {m₀ : ℕ}

theorem exponent_step_bounds (hτ : 0 ≤ τ) (n : ℕ) :
    (1 + τ / 2) * (exponent τ m₀ n : ℝ) ≤ exponent τ m₀ (n + 1) ∧
    (exponent τ m₀ (n + 1) : ℝ) < (1 + τ / 2) * exponent τ m₀ n + 1 := by
  rw [exponent]
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

theorem exponent_iterate (hτ : 0 ≤ τ) (j i : ℕ) (hi : 0 < i) :
    (1 + τ / 2) ^ i * (exponent τ m₀ j : ℝ) ≤ exponent τ m₀ (j + i) ∧
    (exponent τ m₀ (j + i) : ℝ) <
      (1 + τ / 2) ^ i * exponent τ m₀ j + i * (1 + τ / 2) ^ (i - 1) := by
  cases i with
  | zero => omega
  | succ i =>
    induction i with
    | zero => simpa using exponent_step_bounds (m₀ := m₀) hτ j
    | succ i ih =>
      have ha : 1 ≤ 1 + τ / 2 := by linarith only [hτ]
      obtain ⟨hl, hu⟩ := exponent_step_bounds (m₀ := m₀) hτ (j + (i + 1))
      refine ⟨?_, ?_⟩
      · rw [pow_succ, mul_right_comm]
        exact (mul_le_mul_of_nonneg_right (ih (by omega)).1 (by positivity)).trans_eq
          (mul_comm _ _) |>.trans hl
      · have h := mul_lt_mul_of_pos_left (ih (by omega)).2 (show 0 < 1 + τ / 2 by positivity)
        have hp : 1 ≤ (1 + τ / 2) ^ (i + 1) := one_le_pow₀ ha
        simp only [Nat.add_sub_cancel, Nat.cast_succ] at h ⊢
        calc
          _ < (1 + τ / 2) *
                ((1 + τ / 2) ^ (i + 1) * exponent τ m₀ j +
                  ((i : ℝ) + 1) * (1 + τ / 2) ^ i) + 1 :=
            hu.trans (add_lt_add_left h 1)
          _ ≤ (1 + τ / 2) *
                ((1 + τ / 2) ^ (i + 1) * exponent τ m₀ j +
                  ((i : ℝ) + 1) * (1 + τ / 2) ^ i) + (1 + τ / 2) ^ (i + 1) :=
            add_le_add_right hp _
          _ = _ := by simp only [pow_succ (1 + τ / 2)]; ring

theorem exponent_strictMono (hτ : 0 < τ) (hm : 0 < m₀) :
    StrictMono (exponent τ m₀) := by
  apply strictMono_nat_of_lt_succ
  have step n : exponent τ m₀ n < exponent τ m₀ (n + 1) :=
    by
      have hp : 0 < exponent τ m₀ n := by
        induction n with
        | zero => exact hm
        | succ n ih =>
          have h := (exponent_step_bounds (m₀ := m₀) hτ.le n).1
          have hc : (0 : ℝ) < exponent τ m₀ n := by exact_mod_cast ih
          exact_mod_cast (show (0 : ℝ) < exponent τ m₀ (n + 1) from
            (mul_pos (by positivity) hc).trans_le h)
      have h := (exponent_step_bounds (m₀ := m₀) hτ.le n).1
      have hc : (0 : ℝ) < exponent τ m₀ n := by exact_mod_cast hp
      have hgain := mul_pos (half_pos hτ) hc
      exact_mod_cast (show (exponent τ m₀ n : ℝ) < exponent τ m₀ (n + 1) by
        linarith only [h, hgain])
  exact step

theorem base_add_le_exponent (hτ : 0 < τ) (hm : 0 < m₀) (n : ℕ) :
    m₀ + n ≤ exponent τ m₀ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h := exponent_strictMono hτ hm (Nat.lt_succ_self n)
    change exponent τ m₀ n < exponent τ m₀ (n + 1) at h
    omega

theorem radius_strictMono (hτ : 0 < τ) (hm : 0 < m₀) : StrictMono (radius τ m₀) :=
  fun _ _ h => pow_lt_pow_right₀ (by norm_num) (exponent_strictMono hτ hm h)

theorem exponent_tendsto (hτ : 0 < τ) (hm : 0 < m₀) :
    Filter.Tendsto (exponent τ m₀) Filter.atTop Filter.atTop :=
  (exponent_strictMono hτ hm).tendsto_atTop

theorem radius_tendsto (hτ : 0 < τ) (hm : 0 < m₀) :
    Filter.Tendsto (radius τ m₀) Filter.atTop Filter.atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)).comp
    (exponent_tendsto hτ hm)

end IsotropicDrift.Scales
