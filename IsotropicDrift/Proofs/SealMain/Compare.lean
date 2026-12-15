/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Real

/-!
# Comparison of the two rate clauses of Theorem A

The internal Theorem A states the clause with vanishing source with the constant `C p 1` and rate
`mainRate p 1`, the clause with source with `C p s` and `mainRate p s ≤ mainRate p 1`.  The `Frozen`
Theorem A has `C p s` and one rate `γ p s` in both clauses; the constant `max (max (C p s) (C p 1)) 0`
serves both, because `3^{-r m}` is decreasing in `r` and `rs ≤ r1`.
-/

public section

open scoped ENNReal

namespace IsotropicDrift.SealMain

/-- The larger constant and the smaller rate dominate both clauses. -/
theorem sealMain_rate_compare {C₁ Cs C' r₁ rs : ℝ} (hr : rs ≤ r₁) (h₁ : C₁ ≤ C') (h₂ : Cs ≤ C')
    (h₀ : 0 ≤ C') (m : ℕ) :
    ENNReal.ofReal (C₁ * (3 : ℝ) ^ (-(r₁ * m))) ≤ ENNReal.ofReal (C' * (3 : ℝ) ^ (-(rs * m))) ∧
      ENNReal.ofReal (Cs * (3 : ℝ) ^ (-(rs * m))) ≤ ENNReal.ofReal (C' * (3 : ℝ) ^ (-(rs * m))) := by
  have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ (-(rs * m)) := (Real.rpow_pos_of_pos (by norm_num) _).le
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₂ hpos)⟩
  have hexp : (3 : ℝ) ^ (-(r₁ * m)) ≤ (3 : ℝ) ^ (-(rs * m)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg m)))
  exact mul_le_mul h₁ hexp (Real.rpow_pos_of_pos (by norm_num) _).le h₀

end IsotropicDrift.SealMain

end
