/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The numerical budgets for the two local witness families -/

public section

namespace IsotropicDrift.Foundations.GradientCore

/-- The forces at Section 8 use at most half
of e.grad.local. -/
theorem forcing_witness_budget (d : ℕ) {A γ lam : ℝ} (hA : 0 < A) (hlam : 0 < lam)
    (hγ : (8 * (5 : ℝ) ^ d * A ^ (2 * d) * (8 * (48 : ℝ) ^ d / A)) * γ ≤ 1) :
    let T := A * lam / 16
    (3 : ℝ) ^ d / (4 * T) * (16 : ℝ) ^ d * (2 * γ * lam) ≤
      (8 * (5 : ℝ) ^ d * A ^ (2 * d))⁻¹ := by
  dsimp only
  have hden : 0 < 8 * (5 : ℝ) ^ d * A ^ (2 * d) := by positivity
  have he : (3 : ℝ) ^ d / (4 * (A * lam / 16)) * (16 : ℝ) ^ d * (2 * γ * lam) =
      (8 * (48 : ℝ) ^ d / A) * γ := by
    rw [show (48 : ℝ) = 3 * 16 by norm_num, mul_pow]
    field_simp [hA.ne', hlam.ne']
    ring
  rw [he, ← one_div, le_div_iff₀ hden]
  nlinarith only [hγ]

private theorem epsilon_combine {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    let ν : ℝ := 1 / (100 * d)
    (ε ^ (-2 * ν)) ^ (2 * d) * ε ^ (1 / 2 : ℝ) = ε ^ (23 / 50 : ℝ) := by
  dsimp only
  rw [← Real.rpow_mul_natCast hε.le, ← Real.rpow_add hε]
  congr 1
  push_cast
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp [hd']
  ring

/-- The homogeneous small-radius family at Section 8
uses at most half of e.grad.local. The resulting epsilon exponent is 23/50. -/
theorem homogeneous_witness_budget {d : ℕ} (hd : 0 < d) {Cᵦ G Astar ε lam : ℝ}
    (hAstar : 0 < Astar) (hε : 0 < ε) (hlam : 0 < lam)
    (hbudget : (8 * (5 : ℝ) ^ d * Astar ^ (2 * d) *
      ((3 : ℝ) ^ d * (6 / 5 : ℝ) ^ d * 6 ^ d * 256 * Cᵦ ^ 2 * G ^ 2 / Astar)) *
      ε ^ (23 / 50 : ℝ) ≤ 1) :
    let ν : ℝ := 1 / (100 * d)
    let A := Astar * ε ^ (-2 * ν)
    let T := A * lam / 16
    let E := G * ε ^ (-ν) * Real.sqrt lam
    (3 : ℝ) ^ d / T * (6 / 5 : ℝ) ^ d * ((4 * Cᵦ * ε ^ (1 / 4 : ℝ) * E) ^ 2) * 6 ^ d ≤
      (8 * (5 : ℝ) ^ d * A ^ (2 * d))⁻¹ := by
  dsimp only
  let ν : ℝ := 1 / (100 * d)
  let a := ε ^ (-2 * ν)
  let A := Astar * a
  let T := A * lam / 16
  let E := G * ε ^ (-ν) * Real.sqrt lam
  let C := (3 : ℝ) ^ d * (6 / 5 : ℝ) ^ d * 6 ^ d * 256 * Cᵦ ^ 2 * G ^ 2 / Astar
  have ha : 0 < a := Real.rpow_pos_of_pos hε _
  have hA : 0 < A := mul_pos hAstar ha
  have hden : 0 < 8 * (5 : ℝ) ^ d * A ^ (2 * d) := by positivity
  have hεr : (ε ^ (1 / 4 : ℝ)) ^ 2 = ε ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hε.le]
    norm_num
  have hεn : (ε ^ (-ν)) ^ 2 = a := by
    rw [← Real.rpow_mul_natCast hε.le]
    congr 1
    push_cast
    ring
  have he : (3 : ℝ) ^ d / T * (6 / 5 : ℝ) ^ d * ((4 * Cᵦ * ε ^ (1 / 4 : ℝ) * E) ^ 2) * 6 ^ d =
      C * ε ^ (1 / 2 : ℝ) := by
    dsimp only [T, A, E, C]
    rw [mul_pow, mul_pow (4 * Cᵦ), mul_pow (G * ε ^ (-ν)), mul_pow G, hεr, hεn,
      Real.sq_sqrt hlam.le]
    field_simp [hAstar.ne', ha.ne', hlam.ne']
    ring
  change _ ≤ (8 * (5 : ℝ) ^ d * A ^ (2 * d))⁻¹
  rw [he, ← one_div, le_div_iff₀ hden]
  calc
    _ = (8 * (5 : ℝ) ^ d * Astar ^ (2 * d) * C) *
        (a ^ (2 * d) * ε ^ (1 / 2 : ℝ)) := by dsimp only [A]; rw [mul_pow]; ring
    _ ≤ 1 := by rw [epsilon_combine hd hε]; exact hbudget

end IsotropicDrift.Foundations.GradientCore

end
