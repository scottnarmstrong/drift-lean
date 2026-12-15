/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds

/-!
# The Frobenius norm bounds the operator norm

`nl_opNormLe_matNorm`: `OpNormLe M (matNorm M)`, by Cauchy–Schwarz. Used to read the bound
`matNorm (P) ≤ …` of `l.patch`(b) as the operator bound `|P| ≤ …` of the facts of Step 2.
-/

public section

open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem nl_opNormLe_matNorm (M : Mat d) : OpNormLe M (matNorm M) := by
  intro ξ
  have hsq : vecNormSq (matVecMul M ξ) ≤ (matNorm M * vecEuclideanNorm ξ) ^ 2 := by
    have hM : matNorm M ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
      unfold matNorm
      exact Real.sq_sqrt (by positivity)
    have hξ : vecEuclideanNorm ξ ^ 2 = ∑ j, ξ j ^ 2 := by
      rw [vecEuclideanNorm, Real.sq_sqrt (vecNormSq_nonneg ξ), vecNormSq_eq_sum_sq]
    rw [mul_pow, hM, hξ, vecNormSq_eq_sum_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [matVecMul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h0 : 0 ≤ matNorm M * vecEuclideanNorm ξ :=
    mul_nonneg (Real.sqrt_nonneg _) (vecEuclideanNorm_nonneg ξ)
  rw [vecEuclideanNorm]
  exact Real.sqrt_le_iff.mpr ⟨h0, hsq⟩

theorem OpNormLe.of_matNorm_le {M : Mat d} {e : ℝ} (h : matNorm M ≤ e) : OpNormLe M e :=
  (nl_opNormLe_matNorm M).mono h

end IsotropicDrift.Construction

end
