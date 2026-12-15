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
# A positive definite matrix dominating its inverse dominates the identity

If `M` is positive definite and `M⁻¹ ≤ M` then `1 ≤ M`; in particular this holds when `M`
commutes with an involution `R` and `R M⁻¹ R ≤ M` (use of Lemma l.cg(c) at `σ = σ_*`,
Section 10 of the source).
-/

public section

open scoped MatrixOrder

namespace IsotropicDrift.Foundations

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `M⁻¹ ≤ M` forces `1 ≤ M` for positive definite `M` (eigenvalue argument). -/
theorem one_le_of_inv_le {M : Matrix n n ℝ} (hM : M.PosDef) (h : M⁻¹ ≤ M) : 1 ≤ M := by
  have hH := hM.isHermitian
  set U : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ) with hU
  have hpsd : (star U * (M - M⁻¹) * U).PosSemidef :=
    (Matrix.le_iff.mp h).conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub, Matrix.sub_mul, star_mul_mul_eigenvectorUnitary hH,
    star_mul_inv_mul_eigenvectorUnitary hM] at hpsd
  have hd : ∀ a b : n → ℝ, Matrix.diagonal a - Matrix.diagonal b =
      Matrix.diagonal (fun i => a i - b i) := fun a b => by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hd, Matrix.posSemidef_diagonal_iff] at hpsd
  have := (smul_one_le_iff_eigenvalues hH 1).mpr
  rw [one_smul] at this
  refine this fun i => ?_
  have hpos := hM.eigenvalues_pos i
  have hi := hpsd i
  replace hi : 0 ≤ hH.eigenvalues i - (hH.eigenvalues i)⁻¹ := hi
  by_contra hlt
  have h1 : 1 < (hH.eigenvalues i)⁻¹ := (one_lt_inv₀ hpos).mpr (not_le.mp hlt)
  linarith

/-- Lemma l.cg(c) at the reference scalar: if `R` is an involution commuting with the positive
definite matrix `M` and `R M⁻¹ R ≤ M`, then `1 ≤ M`. -/
theorem ge_one_of_ge_inv_of_commute {M R : Matrix n n ℝ} (hM : M.PosDef) (hR : R * R = 1)
    (hRM : R * M = M * R) (h : R * M⁻¹ * R ≤ M) : 1 ≤ M := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hc : R * M⁻¹ = M⁻¹ * R := by
    calc R * M⁻¹ = M⁻¹ * M * R * M⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = M⁻¹ * (R * M) * M⁻¹ := by rw [hRM]; simp only [Matrix.mul_assoc]
      _ = M⁻¹ * R := by
        simp only [Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  rw [hc, Matrix.mul_assoc, hR, Matrix.mul_one] at h
  exact one_le_of_inv_le hM h

end IsotropicDrift.Foundations

end
