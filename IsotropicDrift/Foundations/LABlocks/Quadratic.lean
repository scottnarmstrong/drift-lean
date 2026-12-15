/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Matrix.Order
import IsotropicDrift.Foundations.LABlocks.Spectral
import Mathlib.Analysis.Matrix.PosDef

/-!
# Loewner order and quadratic forms

Translation between the Loewner order `A ≤ B` on real matrices (`Matrix.PosSemidef (B - A)`) and
the quadratic-form inequalities `∀ x, x·Ax ≤ x·Bx`, together with the quadratic-form
consequences of the spectral bounds of `Spectral.lean`.
-/

public section

open scoped MatrixOrder
open Matrix

namespace IsotropicDrift.Foundations

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A Loewner inequality gives the quadratic-form inequality. -/
theorem dot_mulVec_le_of_le {A B : Matrix n n ℝ} (h : A ≤ B) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  have := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at this
  linarith

omit [DecidableEq n] in
/-- The quadratic-form inequality gives the Loewner inequality when `B - A` is symmetric. -/
theorem le_of_dot_mulVec_le {A B : Matrix n n ℝ} (hsym : (B - A).IsHermitian)
    (h : ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x) : A ≤ B := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x => ?_
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  linarith [h x]

/-- `A ≤ c • 1` in quadratic-form terms. -/
theorem dot_mulVec_le_of_le_smul_one {A : Matrix n n ℝ} {c : ℝ} (h : A ≤ c • 1) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ c * (x ⬝ᵥ x) := by
  have := dot_mulVec_le_of_le h x
  simpa [Matrix.smul_mulVec, dotProduct_smul] using this

/-- `c • 1 ≤ A` in quadratic-form terms. -/
theorem dot_mulVec_ge_of_smul_one_le {A : Matrix n n ℝ} {c : ℝ} (h : c • 1 ≤ A) (x : n → ℝ) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  have := dot_mulVec_le_of_le h x
  simpa [Matrix.smul_mulVec, dotProduct_smul] using this

/-- `A ≤ c • 1` from the quadratic-form bound, for symmetric `A`. -/
theorem le_smul_one_of_dot_mulVec_le {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x ≤ c * (x ⬝ᵥ x)) : A ≤ c • 1 := by
  refine le_of_dot_mulVec_le ?_ fun x => ?_
  · have h1 : (c • (1 : Matrix n n ℝ)).IsHermitian := by
      simp [Matrix.IsHermitian]
    exact h1.sub hA
  · simpa [Matrix.smul_mulVec, dotProduct_smul] using h x

/-- `c • 1 ≤ A` from the quadratic-form bound, for symmetric `A`. -/
theorem smul_one_le_of_dot_mulVec_ge {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x) : c • 1 ≤ A := by
  refine le_of_dot_mulVec_le ?_ fun x => ?_
  · have h1 : (c • (1 : Matrix n n ℝ)).IsHermitian := by
      simp [Matrix.IsHermitian]
    exact hA.sub h1
  · simpa [Matrix.smul_mulVec, dotProduct_smul] using h x

/-- `λ_max ≤ trace` in quadratic-form terms: `x·Ax ≤ tr(A) |x|²` for positive semidefinite `A`. -/
theorem dot_mulVec_le_trace_mul {A : Matrix n n ℝ} (hA : A.PosSemidef) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ A.trace * (x ⬝ᵥ x) :=
  dot_mulVec_le_of_le_smul_one (posSemidef_le_trace_smul_one hA) x

end IsotropicDrift.Foundations

end
