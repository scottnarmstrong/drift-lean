/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Matrix

/-!
# Matrix identities for the residual under a signed permutation (`p.records`(v), Section 13)
-/

public section

open scoped Matrix

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem perm_sum_mul_transpose {R : Mat d} (hRR : R * R.transpose = 1) (k m : Fin d) :
    ∑ i, R k i * R m i = if k = m then 1 else 0 := by
  have := congrFun (congrFun hRR k) m
  simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using this

/-- The divergence of the permuted gradient of a matrix field. -/
theorem perm_divergence {R : Mat d} (hRR : R * R.transpose = 1) (w : Fin d → Fin d → Vec d)
    (j : Fin d) :
    ∑ i, (∑ k, ∑ l, (R k i * R l j) • matVecMul R.transpose (w k l)) i =
      ∑ l, R l j * ∑ k, w k l k := by
  have key := perm_sum_mul_transpose hRR
  have h1 : ∀ i, (∑ k, ∑ l, (R k i * R l j) • matVecMul R.transpose (w k l)) i =
      ∑ k, ∑ l, (R k i * R l j) * ∑ m, R m i * w k l m := by
    intro i
    simp [Finset.sum_apply, matVecMul, Matrix.transpose_apply]
  simp only [h1]
  calc ∑ i, ∑ k, ∑ l, (R k i * R l j) * ∑ m, R m i * w k l m
      = ∑ k, ∑ l, R l j * ∑ m, (∑ i, R k i * R m i) * w k l m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ k, ∑ l, R l j * w k l k := by simp [key]
    _ = ∑ l, R l j * ∑ k, w k l k := by
        rw [Finset.sum_comm]
        simp [Finset.mul_sum]

/-- The drift of the permuted data is `Rᵗ` of the drift (Section 13). -/
theorem perm_residual_eq {R : Mat d} (hRR : R * R.transpose = 1) (A : Mat d) (g b : Vec d)
    (ρ : ℝ) (w : Fin d → Fin d → Vec d) (j : Fin d) :
    matVecMul (R.transpose * A * R).transpose (matVecMul R.transpose g) j +
        ρ * matVecMul R.transpose b j -
        ∑ i, (∑ k, ∑ l, (R k i * R l j) • matVecMul R.transpose (w k l)) i =
      matVecMul R.transpose
        (fun l => matVecMul A.transpose g l + ρ * b l - ∑ k, w k l k) j := by
  rw [perm_divergence hRR]
  have h1 : matVecMul (R.transpose * A * R).transpose (matVecMul R.transpose g) =
      matVecMul R.transpose (matVecMul A.transpose g) := by
    change (R.transpose * A * R).transpose *ᵥ (R.transpose *ᵥ g) =
      R.transpose *ᵥ (A.transpose *ᵥ g)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hRR,
      Matrix.mul_one]
  rw [h1]
  simp only [matVecMul, Matrix.transpose_apply, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by ring

end IsotropicDrift.Construction

end
