/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Matrix
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Ambient.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The linear isomorphism `x ↦ Rᵗ x` of an orthogonal matrix

`orthoEquiv R hR : Vec d ≃L[ℝ] Vec d` has `orthoEquiv R hR x = Rᵗ x` and inverse `x ↦ R x`.
-/

@[expose] public section

namespace IsotropicDrift.Foundations

open Matrix PDE

variable {d : ℕ}

/-- `x ↦ Rᵗ x` for orthogonal `R`, with inverse `x ↦ R x`. -/
noncomputable def orthoEquiv (R : Matrix (Fin d) (Fin d) ℝ) (hR : Rᵀ * R = 1) :
    Vec d ≃L[ℝ] Vec d :=
  (LinearEquiv.ofLinearMap (Matrix.toLin' Rᵀ) (Matrix.toLin' R)
    (by rw [← Matrix.toLin'_mul, hR, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, mul_eq_one_comm.1 hR, Matrix.toLin'_one])).toContinuousLinearEquiv

@[simp] theorem orthoEquiv_apply (R : Matrix (Fin d) (Fin d) ℝ) (hR : Rᵀ * R = 1) (x : Vec d) :
    orthoEquiv R hR x = Rᵀ *ᵥ x := rfl

@[simp] theorem orthoEquiv_symm_apply (R : Matrix (Fin d) (Fin d) ℝ) (hR : Rᵀ * R = 1)
    (x : Vec d) : (orthoEquiv R hR).symm x = R *ᵥ x := rfl

theorem vecDot_mulVec_transpose (R : Matrix (Fin d) (Fin d) ℝ) (a b : Vec d) :
    vecDot (Rᵀ *ᵥ a) b = vecDot a (R *ᵥ b) := by
  change (Rᵀ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (R *ᵥ b)
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

theorem vecDot_mulVec_transpose' (R : Matrix (Fin d) (Fin d) ℝ) (a b : Vec d) :
    vecDot a (Rᵀ *ᵥ b) = vecDot (R *ᵥ a) b := by
  have c : ∀ x y : Vec d, vecDot x y = vecDot y x := fun x y => by simp [vecDot, mul_comm]
  rw [c a, c (R *ᵥ a)]
  exact vecDot_mulVec_transpose R b a

theorem vecDot_basisVec_right (a : Vec d) (i : Fin d) : vecDot a (basisVec i) = a i := by
  simp only [vecDot, basisVec, Pi.single_apply, mul_ite, mul_one, mul_zero]
  simp

end IsotropicDrift.Foundations
