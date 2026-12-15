/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# The symmetric part of the inverse

For `a = s + k` with `s` symmetric positive definite and `k` skew-symmetric, the symmetric part
of `a⁻¹` is `(s + kᵗ s⁻¹ k)⁻¹` (Section 3 of the source).
-/

public section

open Matrix

namespace IsotropicDrift.Foundations

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The algebraic identity behind `sym (a⁻¹) = (s + kᵗ s⁻¹ k)⁻¹`, over any index type. -/
theorem half_add_inv_add_transpose_eq {s k : Matrix n n ℝ} (hs : sᵀ = s) (hk : kᵀ = -k)
    (hsu : IsUnit s.det) (hau : IsUnit (s + k).det) :
    (1 / 2 : ℝ) • ((s + k)⁻¹ + ((s + k)⁻¹)ᵀ) = (s + kᵀ * s⁻¹ * k)⁻¹ := by
  have hB : (s + k)ᵀ = s - k := by rw [Matrix.transpose_add, hs, hk, sub_eq_add_neg]
  have hbu : IsUnit (s - k).det := by
    rw [← hB, Matrix.det_transpose]; exact hau
  set S' := s⁻¹ with hS'
  set A' := (s + k)⁻¹ with hA'
  set B' := (s - k)⁻¹ with hB'
  have hsS : s * S' = 1 := Matrix.mul_nonsing_inv _ hsu
  have hSs : S' * s = 1 := Matrix.nonsing_inv_mul _ hsu
  have hAA : (s + k) * A' = 1 := Matrix.mul_nonsing_inv _ hau
  have hBB : (s - k) * B' = 1 := Matrix.mul_nonsing_inv _ hbu
  have hAt : ((s + k)⁻¹)ᵀ = B' := by rw [Matrix.transpose_nonsing_inv, hB]
  have hT : s + kᵀ * S' * k = (s - k) * S' * (s + k) := by
    have e1 : (s - k) * S' * (s + k) = s * S' * s + s * S' * k - k * S' * s - k * S' * k := by
      noncomm_ring
    rw [e1, hsS, hk]
    have e2 : 1 * s = s := one_mul s
    have e3 : (1 : Matrix n n ℝ) * k = k := one_mul k
    have e4 : k * S' * s = k := by rw [Matrix.mul_assoc, hSs, Matrix.mul_one]
    rw [e2, e3, e4]
    noncomm_ring
  rw [hAt]
  symm
  apply Matrix.inv_eq_right_inv
  rw [hT]
  have hA2 : s + k = (2 : ℝ) • s - (s - k) := by module
  have h1 : (s - k) * S' * (s + k) * A' = (s - k) * S' := by
    rw [Matrix.mul_assoc _ (s + k) A', hAA, Matrix.mul_one]
  have h2 : (s - k) * S' * (s + k) * B' = (2 : ℝ) • 1 - (s - k) * S' := by
    rw [hA2]
    have : (s - k) * S' * ((2 : ℝ) • s - (s - k)) * B' =
        (2 : ℝ) • ((s - k) * (S' * s) * B') - (s - k) * S' * ((s - k) * B') := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
    rw [this, hSs, Matrix.mul_one, hBB, Matrix.mul_one]
  rw [Matrix.mul_smul, Matrix.mul_add, h1, h2]
  module

section PDEMat

variable {d : ℕ}

private theorem symm_add_skew (a : PDE.Mat d) : PDE.symmPart a + PDE.skewPart a = a := by
  ext i j
  simp only [PDE.symmPart, PDE.skewPart, Matrix.add_apply]
  ring

private theorem transpose_symmPart (a : PDE.Mat d) : (PDE.symmPart a)ᵀ = PDE.symmPart a :=
  PDE.matTranspose_symmPart a

private theorem transpose_skewPart (a : PDE.Mat d) : (PDE.skewPart a)ᵀ = -PDE.skewPart a :=
  PDE.matTranspose_skewPart a

private theorem symmPart_inv_aux (a : PDE.Mat d) (hs : (PDE.symmPart a).PosDef) :
    IsUnit a.det := by
  have hsk : ∀ x : Fin d → ℝ, x ⬝ᵥ (PDE.skewPart a) *ᵥ x = 0 := fun x => by
    have h1 : x ⬝ᵥ (PDE.skewPart a) *ᵥ x = -(x ⬝ᵥ (PDE.skewPart a) *ᵥ x) := by
      conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_skewPart]
      rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
    linarith
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hz : a *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  by_contra hne
  have hne' : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hpos := hs.dotProduct_mulVec_pos hne'
  have : (x - y) ⬝ᵥ (PDE.symmPart a) *ᵥ (x - y) = 0 := by
    have e : PDE.symmPart a = a - PDE.skewPart a := by
      rw [eq_sub_iff_add_eq, symm_add_skew]
    rw [e, Matrix.sub_mulVec, hz, dotProduct_sub, hsk]
    simp
  simp only [star_trivial] at hpos
  linarith

/-- `sym (a⁻¹) = (s + kᵗ s⁻¹ k)⁻¹` for `a = s + k` with `s = sym a` positive definite,
under the hypothesis `IsUnit a.det`. -/
theorem symmPart_inv_eq (a : PDE.Mat d) (hs : (PDE.symmPart a).PosDef) (hinv : IsUnit a.det) :
    PDE.symmPart a⁻¹ =
      (PDE.symmPart a + (PDE.skewPart a)ᵀ * (PDE.symmPart a)⁻¹ * PDE.skewPart a)⁻¹ := by
  have hsu : IsUnit (PDE.symmPart a).det := (Matrix.isUnit_iff_isUnit_det _).mp hs.isUnit
  have h := half_add_inv_add_transpose_eq (transpose_symmPart a) (transpose_skewPart a) hsu
    (by rwa [symm_add_skew])
  rw [symm_add_skew] at h
  rw [← h, PDE.symmPart_eq_smul_add_transpose]
  rfl

/-- `sym (a⁻¹) = (s + kᵗ s⁻¹ k)⁻¹` with `s = sym a` positive definite; invertibility of `a`
is automatic. -/
theorem symmPart_inv_eq' (a : PDE.Mat d) (hs : (PDE.symmPart a).PosDef) :
    PDE.symmPart a⁻¹ =
      (PDE.symmPart a + (PDE.skewPart a)ᵀ * (PDE.symmPart a)⁻¹ * PDE.skewPart a)⁻¹ :=
  symmPart_inv_eq a hs (symmPart_inv_aux a hs)

end PDEMat

end IsotropicDrift.Foundations

end
