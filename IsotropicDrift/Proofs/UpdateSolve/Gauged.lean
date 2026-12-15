/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds

/-!
# The gauged coefficient `ρ a - h` for a skew `h`

Coercivity and operator bounds of `ρ a - h` for `a` elliptic with `λ = 1`, `ρ > 0` and `h` skew
(`H3`; Section 11).
-/

public section

open PDE
open scoped Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A skew matrix has `ξ · hξ = 0`. -/
theorem vecDot_matVecMul_skew {h : Mat d} (hh : h.transpose = -h) (ξ : Vec d) :
    vecDot ξ (matVecMul h ξ) = 0 := by
  have h1 : vecDot ξ (matVecMul h ξ) = vecDot ξ (matVecMul h.transpose ξ) := by
    change ξ ⬝ᵥ h.mulVec ξ = ξ ⬝ᵥ h.transpose.mulVec ξ
    rw [Matrix.mulVec_transpose, dotProduct_comm ξ (ξ ᵥ* h), Matrix.dotProduct_mulVec]
  have h2 : vecDot ξ (matVecMul h.transpose ξ) = -vecDot ξ (matVecMul h ξ) := by
    rw [hh]
    change ξ ⬝ᵥ (-h).mulVec ξ = -(ξ ⬝ᵥ h.mulVec ξ)
    rw [Matrix.neg_mulVec, dotProduct_neg]
  linarith only [h1, h2]

/-- Coercivity of `ρ a - h`. -/
theorem gauged_coercive {ρ : ℝ} {a h : Mat d} {ξ : Vec d} (hρ : 0 < ρ)
    (ha : vecNormSq ξ ≤ vecDot ξ (matVecMul a ξ)) (hh : h.transpose = -h) :
    ρ * vecNormSq ξ ≤ vecDot ξ (matVecMul (ρ • a - h) ξ) := by
  have he : matVecMul (ρ • a - h) ξ = ρ • matVecMul a ξ - matVecMul h ξ := by
    change (ρ • a - h).mulVec ξ = ρ • a.mulVec ξ - h.mulVec ξ
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hdot : vecDot ξ (ρ • matVecMul a ξ - matVecMul h ξ) =
      ρ * vecDot ξ (matVecMul a ξ) - vecDot ξ (matVecMul h ξ) := by
    change ξ ⬝ᵥ (ρ • a.mulVec ξ - h.mulVec ξ) = ρ * (ξ ⬝ᵥ a.mulVec ξ) - ξ ⬝ᵥ h.mulVec ξ
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [he, hdot, vecDot_matVecMul_skew hh, sub_zero]
  exact mul_le_mul_of_nonneg_left ha hρ.le

/-- Operator bound of `ρ a - h`. -/
theorem gauged_opNormLe {ρ Λ C : ℝ} {a h : Mat d} (hρ : 0 < ρ) (ha : IsEllipticMatrix 1 Λ a)
    (hh : OpNormLe h C) : OpNormLe (ρ • a - h) (ρ * Λ + C) := by
  intro ξ
  have haξ := vecEuclideanNorm_matVecMul_le_of_isEllipticMatrix ha ξ
  have he : matVecMul (ρ • a - h) ξ = ρ • matVecMul a ξ + -matVecMul h ξ := by
    change (ρ • a - h).mulVec ξ = ρ • a.mulVec ξ + -h.mulVec ξ
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_add_neg]
  rw [he]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [vecEuclideanNorm_smul, abs_of_pos hρ, vecEuclideanNorm_neg]
  calc _ ≤ ρ * (Λ * vecEuclideanNorm ξ) + C * vecEuclideanNorm ξ :=
        add_le_add (mul_le_mul_of_nonneg_left haξ hρ.le) (hh ξ)
    _ = _ := by ring

end IsotropicDrift.Construction

end
