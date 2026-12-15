/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.ScaleParametersMShifted
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParameters
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The exponents `m_j` of the stage radii

The exponents satisfy `m_{j+1} = ⌈(1 + τ/2) m_j⌉` (`e.scales`).  This file collects the three
elementary facts used by the clean-cell numerics (Section 11): the growth
`(1 + τ/2) m_j ≤ m_{j+1}`, the ceiling bound `m_{j+1} ≤ (1 + τ/2) m_j + 1`, and the linear growth
`m_base (1 + j τ/2) ≤ m_j`.
-/

public section

namespace IsotropicDrift.UpdateCleanCell

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

/-- The exponents grow at least by the factor `1 + τ/2`. -/
theorem growth_le_mShifted_succ (j : ℕ) :
    (1 + K.tau α / 2) * (S.mShifted j : ℝ) ≤ (S.mShifted (j + 1) : ℝ) := by
  rw [ScaleParameters.mShifted]
  exact Nat.le_ceil _

/-- The ceiling adds at most one. -/
theorem mShifted_succ_le_growth (hτ : 0 ≤ K.tau α) (j : ℕ) :
    (S.mShifted (j + 1) : ℝ) ≤ (1 + K.tau α / 2) * (S.mShifted j : ℝ) + 1 := by
  rw [ScaleParameters.mShifted]
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- The exponents grow linearly in the index, with slope `m_base τ / 2`. -/
theorem mBase_mul_le_mShifted (hτ : 0 ≤ K.tau α) (j : ℕ) :
    (S.mBase : ℝ) * (1 + j * K.tau α / 2) ≤ (S.mShifted j : ℝ) := by
  induction j with
  | zero => simp [ScaleParameters.mShifted]
  | succ j ih =>
    have h1 := growth_le_mShifted_succ S j
    have hm : (0 : ℝ) ≤ S.mBase := Nat.cast_nonneg _
    have h2 : (S.mBase : ℝ) * (1 + ((j + 1 : ℕ) : ℝ) * K.tau α / 2) ≤
        (1 + K.tau α / 2) * ((S.mBase : ℝ) * (1 + j * K.tau α / 2)) := by
      push_cast
      nlinarith only [mul_nonneg (mul_nonneg hm hτ) (mul_nonneg hτ (Nat.cast_nonneg (α := ℝ) j))]
    exact h2.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans h1)

end IsotropicDrift.UpdateCleanCell

end
