/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.OpNorm
public import PDEFoundation.Ambient.Matrix
public import PDEFoundation.Ambient.EuclideanNorm

/-!
# Matrix bookkeeping for the Harnack inputs

Operator-norm and quadratic-form consequences of the bounds used in `l.unit`.
-/

public section

open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem harnack_matVecMul_sub' (A B : Mat d) (ξ : Vec d) :
    matVecMul (A - B) ξ = matVecMul A ξ - matVecMul B ξ := by
  funext i
  simp [matVecMul, sub_mul, Finset.sum_sub_distrib]

theorem harnack_matVecMul_smul' (c : ℝ) (A : Mat d) (ξ : Vec d) :
    matVecMul (c • A) ξ = c • matVecMul A ξ := by
  funext i
  simp [matVecMul, Finset.mul_sum, mul_assoc]

theorem harnack_matVecMul_one' (ξ : Vec d) : matVecMul (1 : Mat d) ξ = ξ := by
  funext i
  simp [matVecMul, Matrix.one_apply]

theorem harnack_vecDot_symmPart (A : Mat d) (ξ : Vec d) :
    vecDot ξ (matVecMul (symmPart A) ξ) = vecDot ξ (matVecMul A ξ) := by
  have h : ∑ i, ∑ j, ξ i * (A j i * ξ j) = ∑ i, ∑ j, ξ i * (A i j * ξ j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [vecDot, matVecMul, symmPart, Finset.mul_sum]
  calc ∑ i, ∑ j, ξ i * ((A i j + A j i) / 2 * ξ j)
      = (∑ i, ∑ j, ξ i * (A i j * ξ j) + ∑ i, ∑ j, ξ i * (A j i * ξ j)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = _ := by rw [h]; ring

theorem harnack_matOpNorm_le_of {A : Mat d} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ ξ, vecEuclideanNorm (matVecMul A ξ) ≤ M * vecEuclideanNorm ξ) : matOpNorm A ≤ M := by
  refine csSup_le ⟨_, 0, by simp [vecEuclideanNorm, vecNormSq, vecDot], rfl⟩ ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  exact (h ξ).trans (mul_le_of_le_one_right hM hξ)

/-- A matrix that is a small perturbation of the identity satisfies the sharp bounds of
(Section 13). -/
theorem harnack_near_identity_sharp {A : Mat d} {ε : ℝ} (hε : ε ≤ 1 / 2)
    (h : ∀ ξ, vecEuclideanNorm (matVecMul (A - 1) ξ) ≤ ε * vecEuclideanNorm ξ) :
    (∀ ξ, vecEuclideanNorm (matVecMul A ξ) ≤ 2 * vecEuclideanNorm ξ) ∧
      ∀ ξ, 1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart A) ξ) := by
  have hA : ∀ ξ, matVecMul A ξ = ξ + matVecMul (A - 1) ξ := fun ξ => by
    rw [harnack_matVecMul_sub', harnack_matVecMul_one']; abel
  refine ⟨fun ξ => ?_, fun ξ => ?_⟩
  · have := vecEuclideanNorm_add_le ξ (matVecMul (A - 1) ξ)
    have h1 := h ξ
    have h2 := vecEuclideanNorm_nonneg ξ
    rw [hA]
    nlinarith
  · rw [harnack_vecDot_symmPart, hA]
    have e : vecDot ξ (ξ + matVecMul (A - 1) ξ) = vecNormSq ξ + vecDot ξ (matVecMul (A - 1) ξ) := by
      simp [vecDot, vecNormSq, mul_add, Finset.sum_add_distrib]
    have h3 := abs_vecDot_le_vecEuclideanNorm_mul ξ (matVecMul (A - 1) ξ)
    have h1 := h ξ
    have h2 := vecEuclideanNorm_nonneg ξ
    have h4 : vecNormSq ξ = vecEuclideanNorm ξ ^ 2 := (vecEuclideanNorm_sq ξ).symm
    have h5 := neg_abs_le (vecDot ξ (matVecMul (A - 1) ξ))
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]

end IsotropicDrift.Construction

end
