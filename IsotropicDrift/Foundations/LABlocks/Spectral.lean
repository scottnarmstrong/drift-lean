/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

/-!
# Spectral comparison with scalar matrices

For a real symmetric matrix `A`, `A ≤ c • 1` in the Loewner order holds exactly when every
eigenvalue is at most `c`, and `c • 1 ≤ A` exactly when every eigenvalue is at least `c`.
Consequences: a positive semidefinite matrix is bounded by its trace (`λ_max ≤ tr`).
-/

public section

open scoped MatrixOrder

namespace IsotropicDrift.Foundations

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Diagonalization: `Uᴴ A U = diag (eigenvalues)` for the eigenvector unitary `U`. -/
theorem star_mul_mul_eigenvectorUnitary {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    star (hA.eigenvectorUnitary : Matrix n n ℝ) * A * (hA.eigenvectorUnitary : Matrix n n ℝ) =
      Matrix.diagonal hA.eigenvalues := by
  have := hA.conjStarAlgAut_star_eigenvectorUnitary
  simpa [Unitary.conjStarAlgAut_star_apply] using this

/-- Loewner comparison `A ≤ c • 1` for a symmetric matrix is a bound on its eigenvalues. -/
theorem le_smul_one_iff_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ) :
    A ≤ c • 1 ↔ ∀ i, hA.eigenvalues i ≤ c := by
  have key : (c • 1 - A).PosSemidef ↔ ∀ i, 0 ≤ c - hA.eigenvalues i := by
    have hu : IsUnit (hA.eigenvectorUnitary : Matrix n n ℝ) := Unitary.isUnit_coe
    rw [← Matrix.IsUnit.posSemidef_star_left_conjugate_iff hu,
      Matrix.mul_sub, Matrix.sub_mul, star_mul_mul_eigenvectorUnitary hA]
    have hU : star (hA.eigenvectorUnitary : Matrix n n ℝ) * (c • 1) *
        (hA.eigenvectorUnitary : Matrix n n ℝ) = c • (1 : Matrix n n ℝ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Unitary.coe_star_mul_self]
    rw [hU]
    have hd : c • (1 : Matrix n n ℝ) - Matrix.diagonal hA.eigenvalues =
        Matrix.diagonal (fun i => c - hA.eigenvalues i) := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hd, Matrix.posSemidef_diagonal_iff]
  rw [Matrix.le_iff, key]
  simp only [sub_nonneg]

/-- Loewner comparison `c • 1 ≤ A` for a symmetric matrix is a lower bound on its eigenvalues. -/
theorem smul_one_le_iff_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ) :
    c • 1 ≤ A ↔ ∀ i, c ≤ hA.eigenvalues i := by
  have key : (A - c • 1).PosSemidef ↔ ∀ i, 0 ≤ hA.eigenvalues i - c := by
    have hu : IsUnit (hA.eigenvectorUnitary : Matrix n n ℝ) := Unitary.isUnit_coe
    rw [← Matrix.IsUnit.posSemidef_star_left_conjugate_iff hu,
      Matrix.mul_sub, Matrix.sub_mul, star_mul_mul_eigenvectorUnitary hA]
    have hU : star (hA.eigenvectorUnitary : Matrix n n ℝ) * (c • 1) *
        (hA.eigenvectorUnitary : Matrix n n ℝ) = c • (1 : Matrix n n ℝ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Unitary.coe_star_mul_self]
    rw [hU]
    have hd : Matrix.diagonal hA.eigenvalues - c • (1 : Matrix n n ℝ) =
        Matrix.diagonal (fun i => hA.eigenvalues i - c) := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hd, Matrix.posSemidef_diagonal_iff]
  rw [Matrix.le_iff, key]
  simp only [sub_nonneg]

/-- A positive semidefinite matrix is bounded above by its trace (`λ_max ≤ tr`). -/
theorem posSemidef_le_trace_smul_one {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    A ≤ A.trace • 1 := by
  rw [le_smul_one_iff_eigenvalues hA.isHermitian]
  intro i
  have htr : A.trace = ∑ j, hA.isHermitian.eigenvalues j := by
    have := congrArg Matrix.trace (star_mul_mul_eigenvectorUnitary hA.isHermitian)
    rw [Matrix.trace_diagonal] at this
    rw [← this, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      (Unitary.mem_iff.mp hA.isHermitian.eigenvectorUnitary.2).2, Matrix.one_mul]
  rw [htr]
  exact Finset.single_le_sum (f := fun j => hA.isHermitian.eigenvalues j)
    (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Diagonalization of the inverse of a positive definite matrix. -/
theorem star_mul_inv_mul_eigenvectorUnitary {A : Matrix n n ℝ} (hA : A.PosDef) :
    star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) * A⁻¹ *
        (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) =
      Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i)⁻¹) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have h1 : (star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) * A⁻¹ *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)) *
        Matrix.diagonal hA.isHermitian.eigenvalues = 1 := by
    rw [← star_mul_mul_eigenvectorUnitary hA.isHermitian]
    calc _ = star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) * (A⁻¹ *
          ((hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
            star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ))
          * A) * (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [(Unitary.mem_iff.mp hA.isHermitian.eigenvectorUnitary.2).2, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one,
          (Unitary.mem_iff.mp hA.isHermitian.eigenvectorUnitary.2).1]
  have h2 : Matrix.diagonal hA.isHermitian.eigenvalues *
      Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    exact mul_inv_cancel₀ (hA.eigenvalues_pos i).ne'
  exact left_inv_eq_right_inv h1 h2

/-- Inverse antitonicity against scalars: `A ≤ L • 1` gives `L⁻¹ • 1 ≤ A⁻¹` for positive definite
`A`. -/
theorem inv_smul_one_le_inv {A : Matrix n n ℝ} (hA : A.PosDef) {L : ℝ}
    (h : A ≤ L • 1) : L⁻¹ • 1 ≤ A⁻¹ := by
  have hH := hA.isHermitian
  have hmu := (le_smul_one_iff_eigenvalues hH L).mp h
  have hu : IsUnit (hH.eigenvectorUnitary : Matrix n n ℝ) := Unitary.isUnit_coe
  rw [Matrix.le_iff, ← Matrix.IsUnit.posSemidef_star_left_conjugate_iff hu, Matrix.mul_sub,
    Matrix.sub_mul, star_mul_inv_mul_eigenvectorUnitary hA]
  have hU : star (hH.eigenvectorUnitary : Matrix n n ℝ) * (L⁻¹ • 1) *
      (hH.eigenvectorUnitary : Matrix n n ℝ) = L⁻¹ • (1 : Matrix n n ℝ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Unitary.coe_star_mul_self]
  rw [hU]
  have hd : Matrix.diagonal (fun i => (hH.eigenvalues i)⁻¹) - L⁻¹ • (1 : Matrix n n ℝ) =
      Matrix.diagonal (fun i => (hH.eigenvalues i)⁻¹ - L⁻¹) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [hd, Matrix.posSemidef_diagonal_iff]
  intro i
  have := inv_anti₀ (hA.eigenvalues_pos i) (hmu i)
  simpa using this

/-- If all eigenvalues of a symmetric `A` have absolute value at most `c`, then
`A * A ≤ c² • 1`. -/
theorem mul_self_le_sq_smul_one {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ i, |hA.eigenvalues i| ≤ c) : A * A ≤ (c ^ 2) • 1 := by
  have hu : IsUnit (hA.eigenvectorUnitary : Matrix n n ℝ) := Unitary.isUnit_coe
  rw [Matrix.le_iff, ← Matrix.IsUnit.posSemidef_star_left_conjugate_iff hu, Matrix.mul_sub,
    Matrix.sub_mul]
  have hU : star (hA.eigenvectorUnitary : Matrix n n ℝ) * ((c ^ 2) • 1) *
      (hA.eigenvectorUnitary : Matrix n n ℝ) = (c ^ 2) • (1 : Matrix n n ℝ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Unitary.coe_star_mul_self]
  have hAA : star (hA.eigenvectorUnitary : Matrix n n ℝ) * (A * A) *
      (hA.eigenvectorUnitary : Matrix n n ℝ) =
      Matrix.diagonal (fun i => hA.eigenvalues i * hA.eigenvalues i) := by
    have e : star (hA.eigenvectorUnitary : Matrix n n ℝ) * (A * A) *
        (hA.eigenvectorUnitary : Matrix n n ℝ) =
        (star (hA.eigenvectorUnitary : Matrix n n ℝ) * A * (hA.eigenvectorUnitary : Matrix n n ℝ)) *
        (star (hA.eigenvectorUnitary : Matrix n n ℝ) * A * (hA.eigenvectorUnitary : Matrix n n ℝ)) := by
      calc _ = star (hA.eigenvectorUnitary : Matrix n n ℝ) * (A *
            ((hA.eigenvectorUnitary : Matrix n n ℝ) * star (hA.eigenvectorUnitary : Matrix n n ℝ))
            * A) * (hA.eigenvectorUnitary : Matrix n n ℝ) := by
              rw [(Unitary.mem_iff.mp hA.eigenvectorUnitary.2).2, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e, star_mul_mul_eigenvectorUnitary hA, Matrix.diagonal_mul_diagonal]
  rw [hU, hAA]
  have hd : (c ^ 2) • (1 : Matrix n n ℝ) -
      Matrix.diagonal (fun i => hA.eigenvalues i * hA.eigenvalues i) =
      Matrix.diagonal (fun i => c ^ 2 - hA.eigenvalues i * hA.eigenvalues i) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [hd, Matrix.posSemidef_diagonal_iff]
  intro i
  have := h i
  have h2 : hA.eigenvalues i * hA.eigenvalues i ≤ c ^ 2 := by
    rw [← abs_mul_abs_self, sq]
    exact mul_self_le_mul_self (abs_nonneg _) this
  simpa using h2

end IsotropicDrift.Foundations

end
