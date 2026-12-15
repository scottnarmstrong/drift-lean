/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Basic.ENNReal.BigOperators
public import IsotropicDrift.Construction.Balls
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Generation depth in the gradient estimate

These estimates sum the contributions of the generations in the iteration of
Section 8. The level totals may be extended nonnegative reals,
as in the eventual integral estimate.
-/

public section

open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

/-- Summing the contributions from at most `n` levels in
Section 8. Here `total j` is the sum of `E + J` at level `j`,
and `output j` is the mass bounded there by `e.grad.O`. -/
theorem sum_level_output_le (n : ℕ) (total output : ℕ → ℝ≥0∞) (C K : ℝ≥0∞)
    (hK : 1 ≤ K)
    (hstep : ∀ j < n, total (j + 1) ≤ K * total j)
    (houtput : ∀ j < n, output j ≤ C * total j) :
    (∑ j ∈ Finset.range n, output j) ≤ C * n * K ^ n * total 0 := by
  have hlevel (j : ℕ) (hj : j ≤ n) : total j ≤ K ^ j * total 0 := by
    induction j with
    | zero => simp only [pow_zero, one_mul, le_refl]
    | succ j ih =>
      calc
        total (j + 1) ≤ K * total j := hstep j (by omega)
        _ ≤ K * (K ^ j * total 0) := mul_le_mul_right (ih (by omega)) _
        _ = K ^ (j + 1) * total 0 := by rw [pow_succ', mul_assoc]
  calc
    _ ≤ ∑ _j ∈ Finset.range n, (C * (K ^ n * total 0)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn := Finset.mem_range.mp hj
      exact (houtput j hjn).trans (mul_le_mul_right
        ((hlevel j hjn.le).trans (mul_le_mul_left (pow_le_pow_right' hK hjn.le) _)) _)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ac_rfl

private theorem natCast_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast n.lt_two_pow_self.le

private theorem two_pow_le {j k : ℕ} (h : j ≤ k) : (2 : ℝ) ^ j ≤ 2 ^ k :=
  pow_le_pow_right₀ (by norm_num) h

/-- The factor at the end of Section 8 grows at most
like `2^(C₁ (n + 10)^2)`. The exponent constant depends only on the
dimension and the constant in the one-level estimate. -/
theorem stage_factor_le_two_pow (d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ L : ℕ, ∀ n : ℕ,
      C * n * (C * (Construction.muStage d n)⁻¹ ^ (d ^ 2) + (11 : ℝ) ^ d * n) ^ n ≤
        (2 : ℝ) ^ (L * (n + 10) ^ 2) := by
  obtain ⟨k, hk⟩ := exists_nat_ge C
  have hCk := hk.trans (natCast_le_two_pow k)
  let M := k + (2 * d) * d ^ 2 + 4 * d + 1
  refine ⟨k + M + 2, fun n => ?_⟩
  let N := n + 10
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hd : (2 * (d : ℝ)) ≤ (2 : ℝ) ^ (2 * d) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using natCast_le_two_pow (2 * d)
  have hE : C * (Construction.muStage d n)⁻¹ ^ (d ^ 2) ≤ (2 : ℝ) ^ (M * N) := by
    rw [Construction.muStage, inv_inv, ← pow_mul]
    calc
      _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (2 * d)) ^ (N * d ^ 2) :=
        mul_le_mul hCk (pow_le_pow_left₀ (by positivity) hd _) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (k + (2 * d) * (N * d ^ 2)) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := by
        apply two_pow_le
        have hkN := Nat.mul_le_mul_left k hN
        have hMN := Nat.mul_le_mul_right N (show k + (2 * d) * d ^ 2 ≤ M by dsimp [M]; omega)
        rw [Nat.add_mul] at hMN
        calc
          _ = k * 1 + (2 * d * d ^ 2) * N := by ring
          _ ≤ k * N + (2 * d * d ^ 2) * N := by omega
          _ ≤ _ := hMN
  have hJ : (11 : ℝ) ^ d * n ≤ (2 : ℝ) ^ (M * N) := by
    calc
      _ ≤ ((2 : ℝ) ^ 4) ^ d * (2 : ℝ) ^ n :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (natCast_le_two_pow n)
          (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (4 * d + n) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := by
        apply two_pow_le
        have h₁ := Nat.mul_le_mul_left (4 * d) hN
        have h₂ := Nat.mul_le_mul_right N (show 4 * d + 1 ≤ M by dsimp [M]; omega)
        rw [Nat.add_mul, one_mul] at h₂
        have hnN : n ≤ N := by dsimp [N]; omega
        simp only [Nat.mul_one] at h₁
        omega
  have hstep : C * (Construction.muStage d n)⁻¹ ^ (d ^ 2) + (11 : ℝ) ^ d * n ≤
      (2 : ℝ) ^ ((M + 1) * N) := by
    calc
      _ ≤ (2 : ℝ) ^ (M * N) + (2 : ℝ) ^ (M * N) := add_le_add hE hJ
      _ = (2 : ℝ) ^ (M * N + 1) := by rw [pow_succ]; ring
      _ ≤ _ := by
        rw [show (M + 1) * N = M * N + N by rw [Nat.add_mul, one_mul]]
        exact two_pow_le (Nat.add_le_add_left hN _)
  have hbase : 0 ≤ C * (Construction.muStage d n)⁻¹ ^ (d ^ 2) + (11 : ℝ) ^ d * n := by
    unfold Construction.muStage
    positivity
  calc
    _ ≤ ((2 : ℝ) ^ k * (2 : ℝ) ^ n) * ((2 : ℝ) ^ ((M + 1) * N)) ^ n :=
      mul_le_mul (mul_le_mul hCk (natCast_le_two_pow n) (by positivity) (by positivity))
        (pow_le_pow_left₀ hbase hstep _) (pow_nonneg hbase _) (by positivity)
    _ = (2 : ℝ) ^ (k + n + (M + 1) * N * n) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := by
      apply two_pow_le
      have hnN : n ≤ N := by dsimp [N]; omega
      have hN2 : N ≤ N ^ 2 := by
        simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left N hN
      have hkN : k ≤ k * N ^ 2 := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (hN.trans hN2)
      have hlast : (M + 1) * N * n ≤ (M + 1) * N ^ 2 := by
        rw [pow_two, ← mul_assoc]
        exact Nat.mul_le_mul_left _ hnN
      change _ ≤ (k + M + 2) * N ^ 2
      calc
        _ ≤ k * N ^ 2 + N ^ 2 + (M + 1) * N ^ 2 :=
          Nat.add_le_add (Nat.add_le_add hkN (hnN.trans hN2)) hlast
        _ = _ := by ring

end IsotropicDrift.Foundations.GradientCore

end
