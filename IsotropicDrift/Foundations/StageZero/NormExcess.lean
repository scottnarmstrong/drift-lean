/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.Excess
public import Mathlib.Analysis.Matrix.Order
import IsotropicDrift.Foundations.StageZero.Excess

/-! # The excess perturbation bound in the operator norm -/

public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.StageZero

open Foundations

private theorem norm_toLp_eq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ = euclNorm v := by
  rw [PiLp.norm_eq_of_L2]
  simp only [Real.norm_eq_abs, abs_mul_abs_self, euclNorm, dotProduct, pow_two]

/-- The operator-norm inequality of Section 10 with A, X and Y
standing for A(Q; a), the common tile mean and the centered average Y_Q.
The upper comparison is the conclusion of l.cg(b) after tiling
(Section 10). -/
theorem excess_le_quarter_add_norm {d : ℕ} {A X Y : Mat2 d} {σ ε : ℝ}
    (hA : A.IsSymm) (hX : X.IsSymm) (hY : Y.IsSymm)
    (hσ : 1 ≤ σ) (hσ₂ : σ ≤ 2) (hε : 0 ≤ ε)
    (hsub : A ≤ X + Y) (hmean : matrixExcess X σ ≤ ε / 4) :
    matrixExcess A σ ≤ ε / 4 + 2 * ‖Y‖ := by
  apply excess_le_quarter_add_two hA hX hY hσ hσ₂ hε (norm_nonneg _) hsub hmean
  intro v
  rw [← norm_toLp_eq, ← norm_toLp_eq]
  exact Y.l2_opNorm_mulVec (WithLp.toLp 2 v)

end IsotropicDrift.StageZero
