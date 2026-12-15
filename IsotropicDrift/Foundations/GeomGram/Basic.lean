/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.Data.Matrix.Mul

/-! # Dot product algebra on `PDE.Vec d`

Small rewriting lemmas connecting `PDE.vecDot` and `PDE.vecEuclideanNorm` (the Euclidean norm
on `PDE.Vec d`, whose own norm is the supremum norm), used by the Gram, radial and least-norm
files of this directory.
-/

public section

open PDE
open scoped BigOperators

namespace IsotropicDrift.Foundations

variable {d : ℕ} {ι : Type*}

/-- `PDE.vecDot` is Mathlib's `dotProduct`. -/
theorem vecDot_eq_dotProduct (x y : Vec d) : vecDot x y = x ⬝ᵥ y := rfl

/-- The dot product of a vector with itself is the square of its Euclidean norm. -/
theorem vecDot_self_eq_sq (x : Vec d) : vecDot x x = vecEuclideanNorm x ^ 2 :=
  (vecEuclideanNorm_sq x).symm

/-- A unit vector has dot product one with itself. -/
theorem vecDot_self_of_unit {x : Vec d} (hx : vecEuclideanNorm x = 1) : vecDot x x = 1 := by
  rw [vecDot_self_eq_sq, hx, one_pow]

/-- The Euclidean norm of zero vanishes. -/
theorem vecEuclideanNorm_zero_vec : vecEuclideanNorm (0 : Vec d) = 0 :=
  vecEuclideanNorm_eq_zero_iff.mpr rfl

/-- Expansion of the squared Euclidean norm of a sum. -/
theorem vecEuclideanNorm_add_sq (x y : Vec d) :
    vecEuclideanNorm (x + y) ^ 2 =
      vecEuclideanNorm x ^ 2 + 2 * vecDot x y + vecEuclideanNorm y ^ 2 := by
  simp only [← vecDot_self_eq_sq]
  simp only [vecDot_eq_dotProduct, add_dotProduct, dotProduct_add, dotProduct_comm y x]
  ring

/-- Expansion of the squared Euclidean norm of a difference. -/
theorem vecEuclideanNorm_sub_sq (x y : Vec d) :
    vecEuclideanNorm (x - y) ^ 2 =
      vecEuclideanNorm x ^ 2 - 2 * vecDot x y + vecEuclideanNorm y ^ 2 := by
  simp only [← vecDot_self_eq_sq]
  simp only [vecDot_eq_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_comm y x]
  ring

variable [Fintype ι]

/-- The dot product with a finite linear combination. -/
theorem vecDot_sum_smul (x : Vec d) (a : ι → ℝ) (v : ι → Vec d) :
    vecDot x (∑ i, a i • v i) = ∑ i, a i * vecDot x (v i) := by
  simp only [vecDot_eq_dotProduct, dotProduct_sum, dotProduct_smul, smul_eq_mul]

/-- The squared Euclidean norm of a finite linear combination is the Gram quadratic form. -/
theorem vecEuclideanNorm_sum_smul_sq (a : ι → ℝ) (v : ι → Vec d) :
    vecEuclideanNorm (∑ i, a i • v i) ^ 2 =
      ∑ i, ∑ j, a i * a j * vecDot (v i) (v j) := by
  rw [← vecDot_self_eq_sq, vecDot_sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vecDot_comm, vecDot_sum_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end IsotropicDrift.Foundations
