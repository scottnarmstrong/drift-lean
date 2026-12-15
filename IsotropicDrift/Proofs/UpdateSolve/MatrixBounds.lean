/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Ambient.CoefficientField
import Mathlib.Topology.Instances.Matrix
import IsotropicDrift.Foundations.RoughGradient.Algebra

/-!
# Operator-norm bounds for matrix fields

Elementary facts on `OpNormLe` used for the coefficient of the trial solves (Section 11): the
entry-sum bound, bounds of a continuous field on a compact set, local closeness of a continuous
field to its value at a point, and the closeness of an elliptic matrix with contrast `Λ ≤ 1 + c₀`
to the identity (`e.ellipticity.sk`).
-/

public section

open Filter Topology
open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem OpNormLe.add {A B : Mat d} {a b : ℝ} (hA : OpNormLe A a) (hB : OpNormLe B b) :
    OpNormLe (A + B) (a + b) := fun ξ => by
  have : matVecMul (A + B) ξ = matVecMul A ξ + matVecMul B ξ := by
    change (A + B).mulVec ξ = A.mulVec ξ + B.mulVec ξ
    rw [Matrix.add_mulVec]
  rw [this, add_mul]
  exact (vecEuclideanNorm_add_le _ _).trans (add_le_add (hA ξ) (hB ξ))

theorem OpNormLe.neg {A : Mat d} {a : ℝ} (hA : OpNormLe A a) : OpNormLe (-A) a := fun ξ => by
  have : matVecMul (-A) ξ = -matVecMul A ξ := by
    change (-A).mulVec ξ = -A.mulVec ξ
    rw [Matrix.neg_mulVec]
  rw [this, vecEuclideanNorm_neg]
  exact hA ξ

theorem OpNormLe.sub {A B : Mat d} {a b : ℝ} (hA : OpNormLe A a) (hB : OpNormLe B b) :
    OpNormLe (A - B) (a + b) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

theorem OpNormLe.mono {A : Mat d} {a b : ℝ} (hA : OpNormLe A a) (hab : a ≤ b) :
    OpNormLe A b := fun ξ =>
  (hA ξ).trans (mul_le_mul_of_nonneg_right hab (vecEuclideanNorm_nonneg ξ))

theorem OpNormLe.smul {A : Mat d} {a : ℝ} (t : ℝ) (hA : OpNormLe A a) :
    OpNormLe (t • A) (|t| * a) := fun ξ => by
  have : matVecMul (t • A) ξ = t • matVecMul A ξ := by
    change (t • A).mulVec ξ = t • A.mulVec ξ
    rw [Matrix.smul_mulVec]
  rw [this, vecEuclideanNorm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA ξ) (abs_nonneg t)

theorem opNormLe_smul_one (t : ℝ) : OpNormLe (t • (1 : Mat d)) |t| := fun ξ => by
  have : matVecMul (t • (1 : Mat d)) ξ = t • ξ := by
    change (t • (1 : Mat d)).mulVec ξ = t • ξ
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [this, vecEuclideanNorm_smul]

theorem OpNormLe.transpose {A : Mat d} {a : ℝ} (ha : 0 ≤ a) (hA : OpNormLe A a) :
    OpNormLe A.transpose a := fun ξ =>
  Foundations.RoughGradient.vecEuclideanNorm_matVecMul_transpose_le ha hA ξ

/-- The operator norm is at most the sum of the absolute values of the entries. -/
theorem opNormLe_entrySum (M : Mat d) : OpNormLe M (∑ i, ∑ j, |M i j|) := by
  intro ξ
  have hξ := vecEuclideanNorm_nonneg ξ
  refine (vecEuclideanNorm_le_sum_abs (matVecMul M ξ)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : |matVecMul M ξ i| ≤ ∑ j, |M i j| * |ξ j| := by
    rw [matVecMul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => abs_mul _ _
  refine h1.trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (abs_apply_le_vecEuclideanNorm ξ j) (abs_nonneg _)

private theorem continuous_entrySum {h : Vec d → Mat d} (hc : Continuous h) :
    Continuous fun y => ∑ i, ∑ j, |h y i j| := by
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (hc.matrix_elem i j).abs

/-- A continuous matrix field has a uniform operator bound on a compact set. -/
theorem exists_opNormLe_of_continuous {K : Set (Vec d)} (hK : IsCompact K) {h : Vec d → Mat d}
    (hc : Continuous h) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, OpNormLe (h y) C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_entrySum hc).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y hy ξ => ?_⟩
  refine (opNormLe_entrySum (h y) ξ).trans (mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg ξ))
  have h1 : ‖∑ i, ∑ j, |h y i j|‖ ≤ C := hC y hy
  exact (le_abs_self _).trans ((by simpa using h1 : abs (∑ i, ∑ j, |h y i j|) ≤ C).trans
    (le_max_left _ _))

/-- A continuous matrix field is, near a point, within `ε` of its value there in operator norm. -/
theorem eventually_opNormLe_sub_of_continuous {h : Vec d → Mat d} (hc : Continuous h)
    (x₀ : Vec d) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 x₀, OpNormLe (h y - h x₀) ε := by
  have hg : Continuous fun y => ∑ i, ∑ j, |h y i j - h x₀ i j| := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((hc.matrix_elem i j).sub continuous_const).abs
  have h0 : (∑ i, ∑ j, |h x₀ i j - h x₀ i j|) = 0 := by simp
  have hev : ∀ᶠ y in 𝓝 x₀, (∑ i, ∑ j, |h y i j - h x₀ i j|) < ε :=
    hg.continuousAt.eventually (gt_mem_nhds (by show (∑ i, ∑ j, |h x₀ i j - h x₀ i j|) < ε; rw [h0]; exact hε))
  filter_upwards [hev] with y hy ξ
  refine (opNormLe_entrySum (h y - h x₀) ξ).trans
    (mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg ξ))
  simpa using hy.le

/-- An elliptic matrix with `λ = 1` and `Λ ≤ 1 + c₀` is within `δ` of `Id` if `c₀ ≤ δ²`
(`e.ellipticity.sk`). -/
theorem opNormLe_sub_one_of_isEllipticMatrix {Λ c₀ δ : ℝ} {a : Mat d}
    (ha : IsEllipticMatrix 1 Λ a) (hΛ : Λ ≤ 1 + c₀) (hc₀ : c₀ ≤ 1) (hδ : 0 ≤ δ)
    (hδc : c₀ ≤ δ ^ 2) : OpNormLe (a - 1) δ := by
  intro ξ
  have hq := ha.coercive ξ
  rw [one_mul] at hq
  have hsq := vecNormSq_matVecMul_le_mul_vecDot_of_isEllipticMatrix ha ξ
  have hξ : 0 ≤ vecNormSq ξ := vecNormSq_nonneg ξ
  have hexp : matVecMul (a - 1) ξ = matVecMul a ξ - ξ := by
    change (a - 1).mulVec ξ = a.mulVec ξ - ξ
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hnorm : vecNormSq (matVecMul (a - 1) ξ) ≤ δ ^ 2 * vecNormSq ξ := by
    rw [hexp]
    have h1 : vecNormSq (matVecMul a ξ - ξ) =
        vecNormSq (matVecMul a ξ) - 2 * vecDot ξ (matVecMul a ξ) + vecNormSq ξ := by
      simp only [vecNormSq, vecDot, Pi.sub_apply]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hΛ1 := ha.lam_le_Lam
    have hΛ2 : Λ - 2 ≤ 0 := by linarith only [hΛ, hc₀]
    have h3 : (Λ - 2) * vecDot ξ (matVecMul a ξ) ≤ (Λ - 2) * vecNormSq ξ :=
      mul_le_mul_of_nonpos_left hq hΛ2
    have h4 : (Λ - 1) * vecNormSq ξ ≤ δ ^ 2 * vecNormSq ξ :=
      mul_le_mul_of_nonneg_right (by linarith only [hΛ, hδc]) hξ
    rw [h1]
    linarith only [hsq, h3, h4]
  rw [← vecEuclideanNorm_sq, ← vecEuclideanNorm_sq, ← mul_pow] at hnorm
  exact le_of_sq_le_sq hnorm (mul_nonneg hδ (vecEuclideanNorm_nonneg ξ))

end IsotropicDrift.Construction

end
