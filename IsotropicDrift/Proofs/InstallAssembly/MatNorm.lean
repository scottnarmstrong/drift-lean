/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.Excess.OpNormFacts

/-!
# The Frobenius norm bounds the operator norm

`|M ξ| ≤ |M|_F |ξ|`, for `M` and for its transpose, and `matOpNorm M ≤ matNorm M`. These are
used in the adapter from `e.rep.profile` (Frobenius norm of the primitive) to the operator norm
of `h^add_γ` in Proposition `p.install`(ii) (Section 13).
-/

public section

open PDE
open scoped BigOperators

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The Frobenius norm is nonnegative. -/
theorem instAsm_matNorm_nonneg (M : Mat d) : 0 ≤ matNorm M := Real.sqrt_nonneg _

/-- `|M ξ| ≤ |M|_F |ξ|` (Cauchy–Schwarz). -/
theorem instAsm_vecNorm_matVecMul_le (M : Mat d) (ξ : Vec d) :
    vecEuclideanNorm (matVecMul M ξ) ≤ matNorm M * vecEuclideanNorm ξ := by
  have h1 : vecNormSq (matVecMul M ξ) ≤ (∑ i, ∑ j, M i j ^ 2) * vecNormSq ξ := by
    rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) ξ
    simpa only [matVecMul_apply] using h
  unfold vecEuclideanNorm matNorm
  have hnn : 0 ≤ ∑ i, ∑ j, M i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul hnn (vecNormSq ξ)]
  exact Real.sqrt_le_sqrt h1

/-- The Frobenius norm of the transpose. -/
theorem instAsm_matNorm_transpose (M : Mat d) : matNorm M.transpose = matNorm M := by
  unfold matNorm
  congr 1
  rw [Finset.sum_comm]
  rfl

/-- `|Mᵀ ξ| ≤ |M|_F |ξ|`. -/
theorem instAsm_vecNorm_matVecMul_transpose_le (M : Mat d) (ξ : Vec d) :
    vecEuclideanNorm (matVecMul M.transpose ξ) ≤ matNorm M * vecEuclideanNorm ξ := by
  have h := instAsm_vecNorm_matVecMul_le M.transpose ξ
  rwa [instAsm_matNorm_transpose] at h

/-- The operator norm is at most the Frobenius norm. -/
theorem instAsm_matOpNorm_le_matNorm (M : Mat d) : matOpNorm M ≤ matNorm M :=
  matOpNorm_le_of_opNormLe (instAsm_matNorm_nonneg M) fun ξ => instAsm_vecNorm_matVecMul_le M ξ

/-- Scaling by a number in `[0, 1]` does not increase the operator norm bound. -/
theorem instAsm_matOpNorm_smul_le (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (M : Mat d) :
    matOpNorm (s • M) ≤ matNorm M := by
  refine matOpNorm_le_of_opNormLe (instAsm_matNorm_nonneg M) fun ξ => ?_
  have h := instAsm_vecNorm_matVecMul_le M ξ
  have e : matVecMul (s • M) ξ = s • matVecMul M ξ := by
    funext i
    simp [matVecMul_apply, Finset.mul_sum, mul_assoc]
  rw [e, vecEuclideanNorm_smul, abs_of_nonneg hs0]
  have h0 := vecEuclideanNorm_nonneg (matVecMul M ξ)
  nlinarith only [h, h0, hs0, hs1]

end IsotropicDrift.Construction

end
