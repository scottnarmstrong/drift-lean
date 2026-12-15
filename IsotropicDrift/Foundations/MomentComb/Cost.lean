/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The comparison cost across generations -/

public section

open Finset

namespace IsotropicDrift.Foundations.MomentComb

/-- Unrolling the first recurrence in Section 14.
`X i` is the drift cost at the first date of level `i`; `Y i` is the remaining drift
cost `X⁺ᵢ`. The coefficients `μ` are nonnegative and nondecreasing, and `C`
is the transfer constant `C_T`. The initial cost `X₀` is zero. -/
theorem comparison_unroll (I : ℕ) (C : ℝ) (X Y μ : ℕ → ℝ) (hC : 1 ≤ C)
    (hX : ∀ i ≤ I, 0 ≤ X i) (hY : ∀ i ≤ I, 0 ≤ Y i)
    (hμ : 0 ≤ μ 0) (hmono : Monotone μ) (hX0 : X 0 = 0)
    (htransfer : ∀ i < I, Y i ≤ C * (X (i + 1) + Y (i + 1))) :
    (∑ i ∈ range (I + 1), μ i * (X i + Y i)) ≤
      (∑ k ∈ range I, (((k + 1 : ℕ) : ℝ) + 1) * C ^ (k + 1) * μ (k + 1) * X (k + 1)) +
        ((I : ℝ) + 1) * C ^ I * μ I * Y I := by
  let bar : ℕ → ℝ := fun k => ((k : ℝ) + 1) * C ^ k * μ k
  have hμall (k : ℕ) : 0 ≤ μ k := hμ.trans (hmono (Nat.zero_le k))
  have hbar (k : ℕ) : 0 ≤ bar k := by
    dsimp only [bar]
    exact mul_nonneg (by positivity) (hμall k)
  change _ ≤ (∑ k ∈ range I, bar (k + 1) * X (k + 1)) + bar I * Y I
  suffices h : ∀ n ≤ I, (∑ i ∈ range (n + 1), μ i * (X i + Y i)) ≤
      (∑ k ∈ range n, bar (k + 1) * X (k + 1)) + bar n * Y n from h I le_rfl
  intro n hn
  induction n with
  | zero => simp [bar, hX0]
  | succ n ih =>
    have hlt : n < I := hn
    have hcoef : bar n * C + μ (n + 1) ≤ bar (n + 1) := by
      have hpow : 1 ≤ C ^ (n + 1) := one_le_pow₀ hC
      have h1 : bar n * C ≤ ((n : ℝ) + 1) * C ^ (n + 1) * μ (n + 1) := by
        calc bar n * C = ((n : ℝ) + 1) * C ^ (n + 1) * μ n := by
              simp only [bar, pow_succ]
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hmono (Nat.le_succ n)) (by positivity)
      have h2 : μ (n + 1) ≤ C ^ (n + 1) * μ (n + 1) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (hμall (n + 1))
      refine (add_le_add h1 h2).trans_eq ?_
      simp only [bar, Nat.cast_add, Nat.cast_one]
      ring
    set z := X (n + 1) + Y (n + 1)
    have hz : 0 ≤ z := add_nonneg (hX (n + 1) hn) (hY (n + 1) hn)
    have hstep : bar n * Y n + μ (n + 1) * z ≤ bar n * (C * z) + μ (n + 1) * z :=
      add_le_add (mul_le_mul_of_nonneg_left (htransfer n hlt) (hbar n)) le_rfl
    have he : bar n * (C * z) + μ (n + 1) * z =
        (bar n * C + μ (n + 1)) * z := by ring
    rw [he] at hstep
    have hfinal := hstep.trans (mul_le_mul_of_nonneg_right hcoef hz)
    calc _ ≤ (∑ k ∈ range n, bar (k + 1) * X (k + 1)) +
          bar n * Y n + μ (n + 1) * z := by
          rw [sum_range_succ]
          exact add_le_add (ih (Nat.le_of_succ_le hn)) le_rfl
      _ ≤ (∑ k ∈ range n, bar (k + 1) * X (k + 1)) + bar (n + 1) * z := by
          rw [add_assoc]
          exact add_le_add le_rfl hfinal
      _ = _ := by rw [sum_range_succ]; dsimp only [z]; ring

/-- The final deterministic cost bound of Section 14 (e.mom.cost).
`A` is the anchor bound `log (2H₀^N)`. `M` is `log M_b`, bounded by the anchor
plus the comparison oscillations by Step 2 and e.mom.cover. `D` is the base drift
sum with its coefficient; `X,Y,μ` are as in `comparison_unroll`. The bounds in
`hcover` use the sparse and leaf comparisons and count the marks in each window
with their multiplicity. `hmarks` is the overlap bound at each level. -/
theorem comparison_cost (d I : ℕ) (Cₛ Cₜ M A D : ℝ) (n B m : ℕ → ℕ) (X Y μ : ℕ → ℝ)
    (hCₛ : 1 ≤ Cₛ) (hCₜ : 1 ≤ Cₜ) (hX : ∀ i ≤ I, 0 ≤ X i)
    (hY : ∀ i ≤ I, 0 ≤ Y i) (hμ : 0 ≤ μ 0) (hmono : Monotone μ) (hX0 : X 0 = 0)
    (htransfer : ∀ i < I, Y i ≤ Cₜ * (X (i + 1) + Y (i + 1)))
    (hmarks : ∀ i < I, m i ≤ 5 ^ d * B i)
    (hcover : M ≤ A + Cₛ * (∑ i ∈ range (I + 1), (n i : ℝ)) +
      Cₛ * (∑ h ∈ range I, (m h : ℝ)) + (∑ i ∈ range (I + 1), μ i * (X i + Y i)) + D) :
    M - A ≤ Cₛ * (∑ i ∈ range (I + 1), (n i : ℝ)) +
      5 ^ d * Cₛ * (∑ h ∈ range I, (B h : ℝ)) +
      ((∑ k ∈ range I, (((k + 1 : ℕ) : ℝ) + 1) * Cₜ ^ (k + 1) * μ (k + 1) * X (k + 1)) +
        ((I : ℝ) + 1) * Cₜ ^ I * μ I * Y I + D) := by
  have hm : (∑ h ∈ range I, (m h : ℝ)) ≤ 5 ^ d * ∑ h ∈ range I, (B h : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun h hh => by exact_mod_cast hmarks h (mem_range.mp hh)
  have hm' := mul_le_mul_of_nonneg_left hm (by linarith only [hCₛ] : 0 ≤ Cₛ)
  rw [← mul_assoc, mul_comm Cₛ] at hm'
  have hsum := comparison_unroll I Cₜ X Y μ hCₜ hX hY hμ hmono hX0 htransfer
  linarith only [hm', hsum, hcover]

end IsotropicDrift.Foundations.MomentComb

end
