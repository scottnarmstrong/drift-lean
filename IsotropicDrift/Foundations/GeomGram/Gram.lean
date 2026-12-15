/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomGram.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Gram bounds for nearly orthogonal unit vectors

For unit vectors `v i` in `PDE.Vec d` with `|v i ⬝ v j| ≤ ε` (`i ≠ j`) and `n` members, the
Gram quadratic form lies between `(1 - (n - 1) ε)` and `(1 + (n - 1) ε)` times `∑ a i ^ 2`.
Consequences: linear independence, positive definiteness of the Gram matrix and the bound
`n ≤ d` (Section 7 of an earlier version, proof of Proposition p.fixed, (E2) and (e);
Section 8 of an earlier version, proof of the clearing proposition, "a Gram matrix").
(the three independence and cardinality statements; the two-sided quadratic form bound is new).
-/

public section

open PDE
open scoped BigOperators

namespace IsotropicDrift.Foundations

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The Gram quadratic form of nearly orthogonal unit vectors differs from `∑ a i ^ 2`
by at most `(n - 1) ε ∑ a i ^ 2`. -/
theorem abs_vecEuclideanNorm_sq_sum_smul_sub_le (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε) (a : ι → ℝ) :
    |vecEuclideanNorm (∑ i, a i • v i) ^ 2 - ∑ i, a i ^ 2| ≤
      ((Fintype.card ι : ℝ) - 1) * ε * ∑ i, a i ^ 2 := by
  classical
  have hsplit : vecEuclideanNorm (∑ i, a i • v i) ^ 2 - ∑ i, a i ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, a i * a j * vecDot (v i) (v j) := by
    rw [vecEuclideanNorm_sum_smul_sq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), vecDot_self_of_unit (hunit i)]
    ring
  have hrow : ∀ i, |∑ j ∈ Finset.univ.erase i, a i * a j * vecDot (v i) (v j)| ≤
      ε * (|a i| * (∑ j, |a j|) - a i ^ 2) := by
    intro i
    have hsum : ∑ j ∈ Finset.univ.erase i, |a j| = (∑ j, |a j|) - |a i| := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      ring
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, |a i * a j * vecDot (v i) (v j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, ε * |a i| * |a j| := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h := hpair (Finset.ne_of_mem_erase hj).symm
        rw [abs_mul, abs_mul, mul_comm (|a i| * |a j|), mul_assoc ε]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by
        rw [← Finset.mul_sum, hsum, ← sq_abs (a i)]
        ring
  have hcheb : (∑ j, |a j|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j, a j ^ 2 := by
    simpa only [Finset.card_univ, sq_abs] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |a j|)
  rw [hsplit]
  calc
    _ ≤ ∑ i, |∑ j ∈ Finset.univ.erase i, a i * a j * vecDot (v i) (v j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ε * (|a i| * (∑ j, |a j|) - a i ^ 2) := Finset.sum_le_sum fun i _ => hrow i
    _ = ε * ((∑ j, |a j|) ^ 2 - ∑ i, a i ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, sq (∑ j, |a j|)]
    _ ≤ ε * ((Fintype.card ι : ℝ) * (∑ i, a i ^ 2) - ∑ i, a i ^ 2) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hcheb _) hε
    _ = _ := by ring

/-- Lower Gram bound: `(1 - (n - 1) ε) ∑ a i ^ 2 ≤ |∑ a i v i| ^ 2`. -/
theorem le_vecEuclideanNorm_sq_sum_smul (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε) (a : ι → ℝ) :
    (1 - ((Fintype.card ι : ℝ) - 1) * ε) * ∑ i, a i ^ 2 ≤
      vecEuclideanNorm (∑ i, a i • v i) ^ 2 := by
  have h := (abs_le.mp (abs_vecEuclideanNorm_sq_sum_smul_sub_le v hunit hε hpair a)).1
  linarith only [h]

/-- Upper Gram bound: `|∑ a i v i| ^ 2 ≤ (1 + (n - 1) ε) ∑ a i ^ 2`. -/
theorem vecEuclideanNorm_sq_sum_smul_le (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε) (a : ι → ℝ) :
    vecEuclideanNorm (∑ i, a i • v i) ^ 2 ≤
      (1 + ((Fintype.card ι : ℝ) - 1) * ε) * ∑ i, a i ^ 2 := by
  have h := (abs_le.mp (abs_vecEuclideanNorm_sq_sum_smul_sub_le v hunit hε hpair a)).2
  linarith only [h]

/-- Unit vectors with `|v i ⬝ v j| ≤ ε` and `(n - 1) ε < 1` are linearly independent. -/
theorem linearIndependent_of_abs_dot_small (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsize : ((Fintype.card ι : ℝ) - 1) * ε < 1) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h := le_vecEuclideanNorm_sq_sum_smul v hunit hε hpair a
  rw [ha, vecEuclideanNorm_zero_vec, zero_pow two_ne_zero] at h
  have hsum : ∑ j, a j ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right h (sub_pos.mpr hsize)
  have hi : a i ^ 2 ≤ ∑ j, a j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (hi.trans hsum) (sq_nonneg _))

/-- The Gram matrix of nearly orthogonal unit vectors is positive definite. -/
theorem posDef_gram_of_abs_dot_small (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsize : ((Fintype.card ι : ℝ) - 1) * ε < 1) :
    (Matrix.of fun i j => vecDot (v i) (v j)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun a ha => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.of_apply, star_trivial, vecDot_comm]
  have hquad : star a ⬝ᵥ (Matrix.of fun i j => vecDot (v i) (v j)).mulVec a =
      vecEuclideanNorm (∑ i, a i • v i) ^ 2 := by
    rw [vecEuclideanNorm_sum_smul_sq, star_trivial]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hquad]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have hpos : 0 < ∑ j, a j ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg (a j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  exact (mul_pos (sub_pos.mpr hsize) hpos).trans_le
    (le_vecEuclideanNorm_sq_sum_smul v hunit hε hpair a)

/-- A linearly independent family in `PDE.Vec d` has at most `d` members. -/
theorem card_le_of_linearIndependent_vec {v : ι → Vec d} (hv : LinearIndependent ℝ v) :
    Fintype.card ι ≤ d := by
  simpa [Vec] using hv.fintype_card_le_finrank

/-- Nearly orthogonal unit vectors with `(n - 1) ε < 1` number at most `d`. -/
theorem card_le_of_abs_dot_small (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsize : ((Fintype.card ι : ℝ) - 1) * ε < 1) :
    Fintype.card ι ≤ d :=
  card_le_of_linearIndependent_vec (linearIndependent_of_abs_dot_small v hunit hε hpair hsize)

/-- If `d ε < 1`, a family of unit vectors with `|v i ⬝ v j| ≤ ε` has at most `d` members.
No bound on the size of the family is assumed (any `d + 1` of its members would be linearly
independent). -/
theorem card_le_of_abs_dot_small_dimensional (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsize : (d : ℝ) * ε < 1) :
    Fintype.card ι ≤ d := by
  by_contra! hc
  let f : Fin (d + 1) ↪ ι :=
    (Fin.castLEEmb hc).trans (Fintype.equivFin ι).symm.toEmbedding
  have ht : ((Fintype.card (Fin (d + 1)) : ℝ) - 1) * ε < 1 := by
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hsize
  have h := card_le_of_abs_dot_small (v ∘ f) (fun i => hunit _) hε
    (fun _ _ hij => hpair (f.injective.ne hij)) ht
  rw [Fintype.card_fin] at h
  omega

/-- A nonzero vector orthogonal to every member of a linearly independent family forces the
family to have fewer than `d` members. -/
theorem card_lt_of_linearIndependent_of_orthogonal {v : ι → Vec d}
    (hv : LinearIndependent ℝ v) {e : Vec d} (he : e ≠ 0) (horth : ∀ i, vecDot (v i) e = 0) :
    Fintype.card ι < d := by
  have hli : LinearIndependent ℝ (fun o : Option ι => o.elim e v) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha o
    rw [Fintype.sum_option] at ha
    simp only [Option.elim_none, Option.elim_some] at ha
    have hdot := congrArg (vecDot e) ha
    have h0 : ∀ i, vecDot e (v i) = 0 := fun i => by rw [vecDot_comm, horth]
    simp only [vecDot_eq_dotProduct] at hdot h0
    rw [dotProduct_add, dotProduct_smul, dotProduct_sum] at hdot
    simp only [dotProduct_smul, h0, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero,
      dotProduct_zero, mul_eq_zero] at hdot
    have hee : e ⬝ᵥ e ≠ 0 := fun h => he (dotProduct_self_eq_zero.mp h)
    have hnone : a none = 0 := hdot.resolve_right hee
    rw [hnone, zero_smul, zero_add] at ha
    cases o with
    | none => exact hnone
    | some i => exact Fintype.linearIndependent_iff.mp hv (fun j => a (some j)) ha i
  have h := card_le_of_linearIndependent_vec hli
  rw [Fintype.card_option] at h
  omega

end IsotropicDrift.Foundations
