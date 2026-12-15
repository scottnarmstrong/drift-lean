/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Depth factors for the sweep

The collar factor is `μ_n⁻¹ = (2d)^(n+10)` (Section 7). The sweep
runs from generation 9 to generation `n+1` (Section 8), and the
printed estimate uses `n-7` factors of `1 + C μ_n⁻¹` (Section 8).
-/

public section

namespace IsotropicDrift.Foundations.SweepCore

open IsotropicDrift.Construction (muStage)

private theorem muStage_inv_eq (d n : ℕ) :
    (muStage d n)⁻¹ = (2 * (d : ℝ)) ^ (n + 10) :=
  inv_inv _

/-- Generations 9 through `n+1`, inclusive, give the count at Section 8. -/
theorem card_sweep_generations (n : ℕ) : (Finset.Icc 9 (n + 1)).card = n - 7 := by
  rw [Nat.card_Icc]
  omega

/-- The last inequality of Section 8, with the new constant fixed before the stage. -/
theorem sweep_depth_le (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 8 ≤ n →
      (1 + a * (muStage d n)⁻¹) ^ (n - 7) ≤
        (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ (2 : ℕ)) := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : 1 ≤ 2 * (d : ℝ) := by linarith only [hdR]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (1 + a) (2 * (d : ℝ)))
    (show (1 : ℝ) < 2 by norm_num)
  have hk₁ : 1 + a ≤ (2 : ℝ) ^ k := (le_max_left _ _).trans hk.le
  have hk₂ : 2 * (d : ℝ) ≤ (2 : ℝ) ^ k := (le_max_right _ _).trans hk.le
  refine ⟨(k + 1 : ℕ), by positivity, ?_⟩
  intro n hn
  rw [muStage_inv_eq]
  have hbase : 0 ≤ 1 + a * (2 * (d : ℝ)) ^ (n + 10) :=
    add_nonneg zero_le_one (mul_nonneg ha (pow_nonneg (zero_le_one.trans hb) _))
  have hfactor : 1 + a * (2 * (d : ℝ)) ^ (n + 10) ≤ ((2 : ℝ) ^ k) ^ (n + 11) := by
    calc
      _ ≤ (1 + a) * (2 * (d : ℝ)) ^ (n + 10) := by
        rw [add_mul, one_mul]
        exact add_le_add_left (one_le_pow₀ hb) _
      _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (n + 10) :=
        mul_le_mul hk₁ (pow_le_pow_left₀ (zero_le_one.trans hb) hk₂ _)
          (pow_nonneg (zero_le_one.trans hb) _) (by positivity)
      _ = _ := (pow_succ' ((2 : ℝ) ^ k) (n + 10)).symm
  have hdepth : (n + 11) * (n - 7) ≤ (n + 10) ^ (2 : ℕ) := by
    rw [pow_two]
    exact (Nat.mul_le_mul_left _ (show n - 7 ≤ n by omega)).trans
      (calc
        (n + 11) * n = n * (n + 11) := Nat.mul_comm _ _
        _ ≤ (n + 9) * (n + 11) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (n + 10) * (n + 10) := by
          simp only [Nat.add_mul, Nat.mul_add]
          omega)
  calc
    _ ≤ (((2 : ℝ) ^ k) ^ (n + 11)) ^ (n - 7) := pow_le_pow_left₀ hbase hfactor _
    _ = (2 : ℝ) ^ (k * ((n + 11) * (n - 7))) := by rw [pow_mul, pow_mul]
    _ ≤ (2 : ℝ) ^ ((k + 1) * ((n + 10) ^ (2 : ℕ))) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (Nat.le_succ k) hdepth)
    _ = _ := by rw [← Real.rpow_natCast]; push_cast; rfl

/-- The factor printed in Section 8 exceeds every fixed exponential at some
stage. This concerns the proof's depth factor, independently of the
optimal operator norm of the sweep. -/
theorem exists_lt_sweep_depth (d : ℕ) (hd : 3 ≤ d) (a D : ℝ) (ha : 0 < a) (hD : 0 ≤ D) :
    ∃ n : ℕ, 8 ≤ n ∧ D ^ (n + 1) < (1 + a * (muStage d n)⁻¹) ^ (n - 7) := by
  let M := max 1 D
  have hM : 1 ≤ M := le_max_left _ _
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : 1 < 2 * (d : ℝ) := by linarith only [hdR]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M ^ (2 : ℕ) / a) hb
  let n := max 15 k
  have hn : 15 ≤ n := le_max_left _ _
  have hk' : k ≤ n + 10 := (le_max_right _ _).trans (Nat.le_add_right _ _)
  refine ⟨n, by omega, ?_⟩
  rw [muStage_inv_eq]
  have hmajor : M ^ (2 : ℕ) < a * (2 * (d : ℝ)) ^ (n + 10) := by
    rw [mul_comm a]
    exact (div_lt_iff₀ ha).mp (hk.trans_le (pow_le_pow_right₀ hb.le hk'))
  calc
    _ ≤ M ^ (n + 1) := pow_le_pow_left₀ hD (le_max_right _ _) _
    _ ≤ M ^ (2 * (n - 7)) := pow_le_pow_right₀ hM (by omega)
    _ = (M ^ (2 : ℕ)) ^ (n - 7) := pow_mul _ _ _
    _ < _ := pow_lt_pow_left₀ (hmajor.trans (lt_one_add _)) (by positivity) (by omega)

end IsotropicDrift.Foundations.SweepCore

end
