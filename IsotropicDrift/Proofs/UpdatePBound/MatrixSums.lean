/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds

/-!
# Operator-norm bounds for sums of matrices (Section 11)

The Frobenius norm bounds the operator norm, `OpNormLe` is stable under finite sums, and a sum over
a set of matrices which are nonzero for at most one index per value of `g ≤ n` has operator norm
at most `(n + 1)` times the bound of one term.
-/

public section

open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem opNormLe_matNorm (M : Mat d) : OpNormLe M (matNorm M) := by
  intro ξ
  have hξ : vecEuclideanNorm ξ = Real.sqrt (∑ j, ξ j ^ 2) := by
    rw [vecEuclideanNorm, vecNormSq_eq_sum_sq]
  have hM : 0 ≤ ∑ i, ∑ j, M i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcs : ∑ i, (∑ j, M i j * ξ j) ^ 2 ≤ (∑ i, ∑ j, M i j ^ 2) * ∑ j, ξ j ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hξ, matNorm, ← Real.sqrt_mul hM, vecEuclideanNorm, vecNormSq_eq_sum_sq]
  exact Real.sqrt_le_sqrt (by simpa only [matVecMul_apply] using hcs)

theorem opNormLe_zero_mat : OpNormLe (0 : Mat d) 0 := fun ξ => by
  have : matVecMul (0 : Mat d) ξ = 0 := by
    funext i
    simp [matVecMul]
  rw [this, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_mul]

theorem opNormLe_sum {ι : Type*} (s : Finset ι) (f : ι → Mat d) (a : ι → ℝ)
    (h : ∀ i ∈ s, OpNormLe (f i) (a i)) : OpNormLe (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using opNormLe_zero_mat
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A sum over a set of matrices which are nonzero for at most one index per value of `g ≤ n`. -/
theorem opNormLe_finsum_mem {ι : Type*} {S : Set ι} {f : ι → Mat d} {A : ℝ} (hA : 0 ≤ A)
    {g : ι → ℕ} {n : ℕ} (hg : ∀ i ∈ S, f i ≠ 0 → g i ≤ n)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, f i ≠ 0 → f j ≠ 0 → g i = g j → i = j)
    (hb : ∀ i ∈ S, OpNormLe (f i) A) : OpNormLe (∑ᶠ i ∈ S, f i) ((n + 1) * A) := by
  classical
  set T := S ∩ Function.support f with hT
  have hTfin : T.Finite := by
    refine Set.Finite.of_injOn (f := g) (t := Set.Iio (n + 1)) (fun i hi => ?_) ?_
      (Set.finite_Iio _)
    · exact Nat.lt_succ_of_le (hg i hi.1 hi.2)
    · intro i hi j hj hij
      exact hinj i hi.1 j hj.1 hi.2 hj.2 hij
  rw [← finsum_mem_inter_support, ← hT, finsum_mem_eq_finite_toFinset_sum _ hTfin]
  have hcard : hTfin.toFinset.card ≤ n + 1 := by
    have hmap : Finset.card hTfin.toFinset ≤ (Finset.range (n + 1)).card := by
      refine Finset.card_le_card_of_injOn g (fun i hi => ?_) ?_
      · exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (hg i (hTfin.mem_toFinset.mp hi).1 (hTfin.mem_toFinset.mp hi).2)))
      · intro i hi j hj hij
        exact hinj i (hTfin.mem_toFinset.mp hi).1 j (hTfin.mem_toFinset.mp hj).1
          (hTfin.mem_toFinset.mp hi).2 (hTfin.mem_toFinset.mp hj).2 hij
    simpa using hmap
  refine (opNormLe_sum hTfin.toFinset f (fun _ => A)
    fun i hi => hb i (hTfin.mem_toFinset.mp hi).1).mono ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hA

end IsotropicDrift.Construction

end
