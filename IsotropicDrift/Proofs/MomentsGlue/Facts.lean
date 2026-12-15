/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Proofs.Moments2.Cells
public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Ambient.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small facts for the glue of Steps 4–5 (Section 14)

* the closed cell is a.e. equal to the open cube, so the normalized norms agree;
* `|ρ - 1| ≤ 1/20 ⇒ |log ρ| ≤ 1/10` (the bound `|log ρ_h| ≤ .1` on `Ω_h`);
* the operator bound and the quadratic form of a transposed matrix;
* `(r^{δ₁})^{-3/2} = (r^{3δ₁/2})⁻¹`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The closed cell is a.e. equal to the open cube of the same center and side. -/
theorem momGlue_cell_ae_eq {r : ℝ} (hr : 0 < r) (j : Fin d → ℤ) :
    momCell r j =ᵐ[volume] cube (r • latticePoint j) r := by
  have e : cube (r • latticePoint j) r = univ.pi fun i =>
      Ioo (r * ((j i : ℝ) - 1 / 2)) (r * ((j i : ℝ) + 1 / 2)) := by
    refine pi_congr rfl fun i _ => ?_
    change Ioo (r * (j i : ℝ) - r / 2) (r * (j i : ℝ) + r / 2) = _
    congr 1 <;> ring
  rw [momCell_eq_pi hr, e]
  rw [Set.pi_univ_Icc, volume_pi]
  exact (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))).symm

/-- The normalized norm depends only on the a.e. class of the set. -/
theorem momGlue_avgLpNorm_congr_set {p : ENNReal} {A B : Set (Vec d)} (h : A =ᵐ[volume] B)
    (f : Vec d → ℝ) : IsotropicDrift.avgLpNorm p A f = IsotropicDrift.avgLpNorm p B f := by
  unfold IsotropicDrift.avgLpNorm
  rw [measure_congr h, Measure.restrict_congr_set h]

/-- The normalized norm on a closed cell equals that on the open cube. -/
theorem momGlue_avgLpNorm_cell {p : ENNReal} {r : ℝ} (hr : 0 < r) (j : Fin d → ℤ)
    (f : Vec d → ℝ) :
    IsotropicDrift.avgLpNorm p (momCell r j) f =
      IsotropicDrift.avgLpNorm p (cube (r • latticePoint j) r) f :=
  momGlue_avgLpNorm_congr_set (momGlue_cell_ae_eq hr j) f

/-- `|ρ - 1| ≤ 1/20` gives `|log ρ| ≤ 1/10`. -/
theorem momGlue_abs_log_le {ρ : ℝ} (h : |ρ - 1| ≤ 1 / 20) : |Real.log ρ| ≤ 1 / 10 := by
  rw [abs_le] at h
  have hpos : 0 < ρ := by linarith only [h.1]
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 := Real.one_sub_inv_le_log_of_pos hpos
  have h3 : 1 - ρ⁻¹ ≥ -(1 / 10) := by
    have : ρ⁻¹ ≤ 11 / 10 := by
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith only [h.1]
    linarith only [this]
  rw [abs_le]
  constructor <;> linarith only [h1, h2, h3, h.2]

/-- `(r^{δ})^{-3/2} = (r^{δ · 3/2})⁻¹` for `r ≥ 0`. -/
theorem momGlue_T0_pow {r δ : ℝ} (hr : 0 ≤ r) :
    (r ^ δ) ^ (-(3 / 2 : ℝ)) = (r ^ (δ * (3 / 2)))⁻¹ := by
  rw [← Real.rpow_mul hr, mul_neg, Real.rpow_neg hr]

/-- The adjoint identity `x · Aᵀ y = A x · y`. -/
theorem momGlue_vecDot_transpose (x y : Vec d) (A : Mat d) :
    vecDot x (matVecMul A.transpose y) = vecDot (matVecMul A x) y := by
  change dotProduct x (A.transpose.mulVec y) = dotProduct (A.mulVec x) y
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- The quadratic form of the transpose is that of the matrix. -/
theorem momGlue_quad_transpose (ξ : Vec d) (A : Mat d) :
    vecDot ξ (matVecMul A.transpose ξ) = vecDot ξ (matVecMul A ξ) := by
  rw [momGlue_vecDot_transpose]
  change dotProduct (A.mulVec ξ) ξ = dotProduct ξ (A.mulVec ξ)
  exact dotProduct_comm _ _

/-- The operator bound is inherited by the transpose. -/
theorem momGlue_transpose_bound {A : Mat d} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul A ξ) ≤ B * vecEuclideanNorm ξ) (ξ : Vec d) :
    vecEuclideanNorm (matVecMul A.transpose ξ) ≤ B * vecEuclideanNorm ξ := by
  set η := matVecMul A.transpose ξ with hη
  have h1 : vecEuclideanNorm η ^ 2 = vecDot η (matVecMul A.transpose ξ) := by
    rw [vecEuclideanNorm_sq]; rfl
  have h2 : vecDot η (matVecMul A.transpose ξ) = vecDot (matVecMul A η) ξ :=
    momGlue_vecDot_transpose η ξ A
  have h3 : vecDot (matVecMul A η) ξ ≤ vecEuclideanNorm (matVecMul A η) * vecEuclideanNorm ξ :=
    (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul _ _)
  have h4 : vecEuclideanNorm (matVecMul A η) * vecEuclideanNorm ξ ≤
      B * vecEuclideanNorm η * vecEuclideanNorm ξ :=
    mul_le_mul_of_nonneg_right (h η) (vecEuclideanNorm_nonneg _)
  rcases (vecEuclideanNorm_nonneg η).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hB (vecEuclideanNorm_nonneg _)
  · have : vecEuclideanNorm η * vecEuclideanNorm η ≤
        vecEuclideanNorm η * (B * vecEuclideanNorm ξ) := by
      calc vecEuclideanNorm η * vecEuclideanNorm η = vecEuclideanNorm η ^ 2 := by ring
        _ ≤ B * vecEuclideanNorm η * vecEuclideanNorm ξ := by
          linarith only [h1, h2, h3, h4]
        _ = vecEuclideanNorm η * (B * vecEuclideanNorm ξ) := by ring
    exact le_of_mul_le_mul_left this hpos

end IsotropicDrift.Construction

end
