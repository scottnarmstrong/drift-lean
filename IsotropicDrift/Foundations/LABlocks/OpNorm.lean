/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Matrix
public import Mathlib.Analysis.Matrix.Order
import IsotropicDrift.Foundations.LABlocks.Quadratic
import IsotropicDrift.Foundations.LABlocks.Spectral
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Module

/-!
# Euclidean operator norm bounds

`OpNormLE A r` says `|A x| ≤ r |x|` for the Euclidean norm on `n → ℝ` (any finite index type,
in particular `Fin d ⊕ Fin d` for the `2d × 2d` blocks); `MatOpNormLE` is the same for
`PDE.Mat d` with `PDE.vecEuclideanNorm`. Entry bounds `|A i j| ≤ K` give `|A| ≤ |n| K`, and
`-c ≤ A ≤ c` in the Loewner order gives `|A| ≤ c` for symmetric `A`.
-/

public section

open scoped MatrixOrder
open Matrix

namespace IsotropicDrift.Foundations

/-- The Euclidean norm of a vector indexed by a finite type. -/
@[expose] noncomputable def euclNorm {n : Type*} [Fintype n] (x : n → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ x)

/-- `|A| ≤ r` for the Euclidean operator norm of a square matrix. -/
@[expose] def OpNormLE {n : Type*} [Fintype n] (A : Matrix n n ℝ) (r : ℝ) : Prop :=
  ∀ x : n → ℝ, euclNorm (A *ᵥ x) ≤ r * euclNorm x

/-- `|A| ≤ r` for `A : PDE.Mat d`, with `PDE.vecEuclideanNorm`. -/
@[expose] def MatOpNormLE {d : ℕ} (A : PDE.Mat d) (r : ℝ) : Prop :=
  ∀ x : PDE.Vec d, PDE.vecEuclideanNorm (PDE.matVecMul A x) ≤ r * PDE.vecEuclideanNorm x

theorem matOpNormLE_iff {d : ℕ} (A : PDE.Mat d) (r : ℝ) :
    MatOpNormLE A r ↔ OpNormLE A r := Iff.rfl

section Basic

variable {n : Type*} [Fintype n]

theorem euclNorm_nonneg (x : n → ℝ) : 0 ≤ euclNorm x := Real.sqrt_nonneg _

theorem dot_self_nonneg' (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem euclNorm_sq (x : n → ℝ) : euclNorm x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (dot_self_nonneg' x)

theorem sq_apply_le_dot_self (x : n → ℝ) (i : n) : x i ^ 2 ≤ x ⬝ᵥ x := by
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)

theorem abs_apply_le_euclNorm (x : n → ℝ) (i : n) : |x i| ≤ euclNorm x :=
  Real.abs_le_sqrt (by simpa [sq] using sq_apply_le_dot_self x i)

/-- Entries are bounded by the operator norm. -/
theorem abs_apply_le_of_opNormLE [DecidableEq n] {A : Matrix n n ℝ} {r : ℝ} (h : OpNormLE A r)
    (i j : n) : |A i j| ≤ r := by
  have h1 := h (Pi.single j 1)
  have h2 : euclNorm (Pi.single j (1 : ℝ) : n → ℝ) = 1 := by
    simp [euclNorm]
  rw [h2, mul_one] at h1
  have h3 : (A *ᵥ (Pi.single j (1 : ℝ) : n → ℝ)) i = A i j := by
    simp
  calc |A i j| = |(A *ᵥ (Pi.single j (1 : ℝ) : n → ℝ)) i| := by rw [h3]
    _ ≤ _ := abs_apply_le_euclNorm _ i
    _ ≤ r := h1

/-- Entry bound to operator norm bound: `|A| ≤ |n| · max |A i j|`. -/
theorem opNormLE_of_abs_apply_le {A : Matrix n n ℝ} {K : ℝ} (h : ∀ i j, |A i j| ≤ K) :
    OpNormLE A ((Fintype.card n : ℝ) * K) := by
  intro x
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [euclNorm]
  have hK : 0 ≤ K := by
    obtain ⟨i⟩ := hn
    exact (abs_nonneg _).trans (h i i)
  have key : ∀ i, (A *ᵥ x) i ^ 2 ≤ ((Fintype.card n : ℝ) * K ^ 2) * (x ⬝ᵥ x) := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x
    have h1 : ∑ j, A i j ^ 2 ≤ (Fintype.card n : ℝ) * K ^ 2 := by
      calc ∑ j, A i j ^ 2 ≤ ∑ _j : n, K ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
        _ = _ := by simp
    have h2 : ∑ j, x j ^ 2 = x ⬝ᵥ x := by simp [dotProduct, sq]
    calc (A *ᵥ x) i ^ 2 = (∑ j, A i j * x j) ^ 2 := rfl
      _ ≤ (∑ j, A i j ^ 2) * ∑ j, x j ^ 2 := hcs
      _ ≤ ((Fintype.card n : ℝ) * K ^ 2) * (x ⬝ᵥ x) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (dot_self_nonneg' x)
  have hsum : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤
      ((Fintype.card n : ℝ) * K) ^ 2 * (x ⬝ᵥ x) := by
    calc (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ∑ i, (A *ᵥ x) i ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ _i : n, ((Fintype.card n : ℝ) * K ^ 2) * (x ⬝ᵥ x) :=
          Finset.sum_le_sum fun i _ => key i
      _ = ((Fintype.card n : ℝ) * K) ^ 2 * (x ⬝ᵥ x) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hc : 0 ≤ (Fintype.card n : ℝ) * K := by positivity
  unfold euclNorm
  calc Real.sqrt ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))
      ≤ Real.sqrt (((Fintype.card n : ℝ) * K) ^ 2 * (x ⬝ᵥ x)) := Real.sqrt_le_sqrt hsum
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

/-- `|A x|² = x · (Aᵀ A) x`. -/
theorem dot_mulVec_self {A : Matrix n n ℝ} (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (Aᵀ * A) *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec,
    dotProduct_comm]

/-- Entry bound for `2d × 2d` blocks: `|X| ≤ 2d · max |X a b|`. -/
theorem opNormLE_blocks_of_abs_apply_le {d : ℕ} {X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {K : ℝ} (h : ∀ a b, |X a b| ≤ K) : OpNormLE X (2 * d * K) := by
  have := opNormLE_of_abs_apply_le h
  simpa [Fintype.card_sum, two_mul] using this

end Basic

section Symmetric

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A symmetric matrix squeezed between `-c` and `c` in the Loewner order has operator norm at
most `c`. -/
theorem opNormLE_of_loewner {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h₁ : (-c) • 1 ≤ A) (h₂ : A ≤ c • 1) : OpNormLE A c := by
  intro x
  have hev : ∀ i, |hA.eigenvalues i| ≤ c := fun i =>
    abs_le.mpr ⟨(smul_one_le_iff_eigenvalues hA (-c)).mp h₁ i,
      (le_smul_one_iff_eigenvalues hA c).mp h₂ i⟩
  have hsq := dot_mulVec_le_of_le_smul_one (mul_self_le_sq_smul_one hA hev) x
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have h3 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (c * euclNorm x) ^ 2 := by
    rw [dot_mulVec_self, hAt, mul_pow, euclNorm_sq]
    exact hsq
  unfold euclNorm at h3 ⊢
  calc Real.sqrt ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) ≤ Real.sqrt ((c * Real.sqrt (x ⬝ᵥ x)) ^ 2) :=
        Real.sqrt_le_sqrt h3
    _ = c * Real.sqrt (x ⬝ᵥ x) := Real.sqrt_sq (mul_nonneg hc (Real.sqrt_nonneg _))

/-- Loewner sandwich `(1 - x) ≤ A ≤ (1 + x)` gives `|A - 1| ≤ x` (Section 10). -/
theorem opNormLE_sub_one_of_loewner {A : Matrix n n ℝ} (hA : A.IsHermitian) {x : ℝ} (hx : 0 ≤ x)
    (h₁ : (1 - x) • 1 ≤ A) (h₂ : A ≤ (1 + x) • 1) : OpNormLE (A - 1) x := by
  have hs : (A - 1).IsHermitian := hA.sub Matrix.isHermitian_one
  apply opNormLE_of_loewner hs hx
  · have : (-x) • (1 : Matrix n n ℝ) = (1 - x) • 1 - 1 := by module
    rw [this]
    exact sub_le_sub_right h₁ 1
  · have : x • (1 : Matrix n n ℝ) = (1 + x) • 1 - 1 := by module
    rw [this]
    exact sub_le_sub_right h₂ 1

end Symmetric

end IsotropicDrift.Foundations

end
