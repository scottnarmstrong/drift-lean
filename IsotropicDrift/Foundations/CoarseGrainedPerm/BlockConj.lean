/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.Defs

/-!
# Orthogonal conjugation of the block matrix `𝐀_c`

For an orthogonal `R` (`Rᵗ R = 1`), `𝐀_{Rᵗ c R} = diag(Rᵗ, Rᵗ) 𝐀_c diag(R, R)`, because
the symmetric part, the skew part and the inverse of the symmetric part are all conjugated.
-/

@[expose] public section

open Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- `diag(R, R)` on `ℝ^d × ℝ^d`. -/
def diagBlock (R : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks R 0 0 R

theorem diagBlock_transpose (R : Matrix (Fin d) (Fin d) ℝ) :
    (diagBlock R)ᵀ = diagBlock Rᵀ := by
  simp [diagBlock, fromBlocks_transpose]

theorem diagBlock_mul (R S : Matrix (Fin d) (Fin d) ℝ) :
    diagBlock R * diagBlock S = diagBlock (R * S) := by
  simp [diagBlock, fromBlocks_multiply]

theorem diagBlock_one : diagBlock (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  simp [diagBlock, fromBlocks_one]

theorem diagBlock_transpose_mul_self {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) :
    (diagBlock R)ᵀ * diagBlock R = 1 := by
  rw [diagBlock_transpose, diagBlock_mul, hR, diagBlock_one]

theorem diagBlock_mul_transpose_self {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) :
    diagBlock R * (diagBlock R)ᵀ = 1 := by
  have h : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  rw [diagBlock_transpose, diagBlock_mul, h, diagBlock_one]

section Conj

variable {R : Matrix (Fin d) (Fin d) ℝ}

private theorem conj_mul (hR : Rᵀ * R = 1) (X Y : Matrix (Fin d) (Fin d) ℝ) :
    (Rᵀ * X * R) * (Rᵀ * Y * R) = Rᵀ * (X * Y) * R := by
  have h : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  calc (Rᵀ * X * R) * (Rᵀ * Y * R) = Rᵀ * X * (R * Rᵀ) * Y * R := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_one, Matrix.mul_assoc]

private theorem conj_transpose (X : Matrix (Fin d) (Fin d) ℝ) :
    (Rᵀ * X * R)ᵀ = Rᵀ * Xᵀ * R := by
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

private theorem conj_inv (hR : Rᵀ * R = 1) (X : Matrix (Fin d) (Fin d) ℝ) :
    (Rᵀ * X * R)⁻¹ = Rᵀ * X⁻¹ * R := by
  have h : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  have hdet : (Rᵀ * X * R).det = X.det := by
    have h1 : R.det * R.det = 1 := by
      have := congrArg Matrix.det hR
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc R.det * X.det * R.det = (R.det * R.det) * X.det := by ring
      _ = X.det := by rw [h1, one_mul]
  by_cases hX : IsUnit X.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [conj_mul hR, Matrix.mul_nonsing_inv _ hX]
    simpa using hR
  · have h2 : ¬ IsUnit (Rᵀ * X * R).det := by rwa [hdet]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hX, Matrix.nonsing_inv_apply_not_isUnit _ h2]
    simp

theorem symmPart_conj (X : Matrix (Fin d) (Fin d) ℝ) :
    PDE.symmPart (Rᵀ * X * R) = Rᵀ * PDE.symmPart X * R := by
  rw [PDE.symmPart_eq_smul_add_transpose, PDE.symmPart_eq_smul_add_transpose]
  change (1 / 2 : ℝ) • (Rᵀ * X * R + (Rᵀ * X * R)ᵀ) = Rᵀ * ((1 / 2 : ℝ) • (X + Xᵀ)) * R
  rw [conj_transpose]
  simp [Matrix.mul_add, Matrix.add_mul]

theorem skewPart_conj (X : Matrix (Fin d) (Fin d) ℝ) :
    PDE.skewPart (Rᵀ * X * R) = Rᵀ * PDE.skewPart X * R := by
  rw [PDE.skewPart_eq_smul_sub_transpose, PDE.skewPart_eq_smul_sub_transpose]
  change (1 / 2 : ℝ) • (Rᵀ * X * R - (Rᵀ * X * R)ᵀ) = Rᵀ * ((1 / 2 : ℝ) • (X - Xᵀ)) * R
  rw [conj_transpose]
  simp [Matrix.mul_sub, Matrix.sub_mul]

/-- `𝐀_{Rᵗ c R} = diag(Rᵗ, Rᵗ) 𝐀_c diag(R, R)` for orthogonal `R`. -/
theorem blockMatrix_conj (hR : Rᵀ * R = 1) (c : Matrix (Fin d) (Fin d) ℝ) :
    blockMatrix (Rᵀ * c * R) = diagBlock Rᵀ * blockMatrix c * diagBlock R := by
  unfold blockMatrix diagBlock
  rw [symmPart_conj, skewPart_conj, conj_inv hR, fromBlocks_multiply, fromBlocks_multiply]
  have e1 : ∀ X Y : Matrix (Fin d) (Fin d) ℝ, Rᵀ * X * R * (Rᵀ * Y * R) = Rᵀ * (X * Y) * R :=
    conj_mul hR
  simp only [conj_transpose, e1, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul]

end Conj

end IsotropicDrift.Foundations
