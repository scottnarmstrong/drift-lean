/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Iterating the deficit inequality

The quadratic error is absorbed at small contrast and the geometric decrease
along each residue class yields the rate in Section 10.
-/

public section

namespace IsotropicDrift.Proofs.Contraction

/-- The quadratic error in the Claim is absorbed by one half of its linear decrease. -/
theorem deficit_step_le {D E T Dopp c₀ ν : ℝ}
    (hD : 0 ≤ D) (hT : T ^ 2 ≤ D * Dopp)
    (hsum : D + Dopp ≤ 2 * c₀) (hc₀ : 8 * c₀ ≤ ν)
    (hstep : E ≤ (1 - 2 * ν) * D + 2 * (T - D) ^ 2) :
    E ≤ (1 - ν) * D := by
  have hsquare : (T - D) ^ 2 ≤ 2 * T ^ 2 + 2 * D ^ 2 := by
    nlinarith only [sq_nonneg (T + D)]
  have herror : 2 * (T - D) ^ 2 ≤ ν * D := calc
    2 * (T - D) ^ 2 ≤ 2 * (2 * T ^ 2 + 2 * D ^ 2) := by linarith only [hsquare]
    _ ≤ 4 * D * (D + Dopp) := by nlinarith only [hT]
    _ ≤ 4 * D * (2 * c₀) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (8 * c₀) * D := by ring
    _ ≤ ν * D := mul_le_mul_of_nonneg_right hc₀ hD
  calc
    E ≤ (1 - 2 * ν) * D + 2 * (T - D) ^ 2 := hstep
    _ ≤ (1 - 2 * ν) * D + ν * D := add_le_add_right herror _
    _ = (1 - ν) * D := by ring

private theorem le_geometric_of_step {k M r n : ℕ} {q B : ℝ} {F : ℕ → ℝ}
    (hq : 0 ≤ q) (hbase : F r ≤ B)
    (hstep : ∀ j, j + k ≤ M → F (j + k) ≤ q * F j)
    (hn : r + n * k ≤ M) :
    F (r + n * k) ≤ q ^ n * B := by
  induction n with
  | zero => simpa only [Nat.zero_mul, add_zero, pow_zero, one_mul] using hbase
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hn ⊢
    calc
      F (r + n * k + k) ≤ q * F (r + n * k) := hstep _ hn
      _ ≤ q * (q ^ n * B) := mul_le_mul_of_nonneg_left (ih (by omega)) hq
      _ = q ^ (n + 1) * B := by rw [pow_succ']; ring

/-- A single dimensional exponent works for every sequence obeying the deficit
recurrence, including the incomplete final block of scales. -/
theorem exists_deficit_decay_rate (k : ℕ) (hk : 0 < k) {q : ℝ}
    (hq₀ : 1 / 2 ≤ q) (hq₁ : q < 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 32 ∧
      ∀ (F : ℕ → ℝ) (B : ℝ), 0 ≤ B →
      ∀ M, (∀ j ≤ M, F j ≤ B) →
      (∀ j, j + k ≤ M → F (j + k) ≤ q * F j) →
      ∀ m ≤ M, F m ≤ 2 * (3 : ℝ) ^ (-(γ * m)) * B := by
  have hq : 0 < q := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hq₀
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  let γ₀ := -Real.log q / ((k : ℝ) * Real.log 3)
  have hγ₀ : 0 < γ₀ :=
    div_pos (neg_pos.mpr (Real.log_neg hq hq₁)) (mul_pos hk' hlog)
  let γ := min (1 / 32 : ℝ) γ₀
  have hγ : 0 < γ := lt_min (by norm_num) hγ₀
  refine ⟨γ, hγ, min_le_left _ _, fun F B hB M hbase hstep m hm => ?_⟩
  have hqeq : q = (3 : ℝ) ^ (-(γ₀ * k)) := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_log hq]
    congr 1
    dsimp only [γ₀]
    field_simp
  have hqle : q ≤ (3 : ℝ) ^ (-(γ * k)) := by
    conv_lhs => rw [hqeq]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hk'.le)
  have hqrem : (3 : ℝ) ^ (γ * (m % k : ℕ)) ≤ 2 := calc
    (3 : ℝ) ^ (γ * (m % k : ℕ)) ≤ (3 : ℝ) ^ (γ₀ * k) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact mul_le_mul (min_le_right _ _) (by exact_mod_cast (Nat.mod_lt m hk).le)
        (Nat.cast_nonneg _) hγ₀.le
    _ = q⁻¹ := by rw [hqeq, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), neg_neg]
    _ ≤ 2 := by
      rw [← one_div]
      exact (div_le_iff₀ hq).2 (by linarith only [hq₀])
  have hdecomp : m % k + m / k * k = m := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div m k
  have hindex : m % k + m / k * k ≤ M := hdecomp.symm ▸ hm
  have hgeom : F (m % k + m / k * k) ≤ q ^ (m / k) * B := le_geometric_of_step hq.le (hbase (m % k) ((Nat.mod_le m k).trans hm))
      hstep hindex
  rw [hdecomp] at hgeom
  have hexp : (-(γ * (k : ℝ))) * (m / k : ℕ) =
      -(γ * (m : ℝ)) + γ * (m % k : ℕ) := by
    have he := congrArg (fun j : ℕ => (j : ℝ)) hdecomp
    push_cast at he
    rw [← he]
    ring
  calc
    F m ≤ q ^ (m / k) * B := hgeom
    _ ≤ ((3 : ℝ) ^ (-(γ * k))) ^ (m / k) * B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hqle _) hB
    _ = ((3 : ℝ) ^ (-(γ * m)) * (3 : ℝ) ^ (γ * (m % k : ℕ))) * B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hexp,
        Real.rpow_add (by norm_num)]
    _ ≤ 2 * (3 : ℝ) ^ (-(γ * m)) * B := by
      rw [mul_comm (2 : ℝ) ((3 : ℝ) ^ (-(γ * m)))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqrem
        (Real.rpow_nonneg (by norm_num) _)) hB

end IsotropicDrift.Proofs.Contraction

end
