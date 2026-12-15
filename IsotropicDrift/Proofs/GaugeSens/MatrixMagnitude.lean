/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.OpNorm
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.CStarAlgebra.Matrix
import PDEFoundation.Ambient.HilbertVec

/-!
# Euclidean operator norm of the coefficients

Identify the coefficient norm with the norm of the corresponding operator
on the Hilbert carrier, for the pointwise and measurability estimates.
-/

public section

open PDE Matrix Set
open scoped Matrix.Norms.Elementwise

namespace IsotropicDrift.Construction

variable {d : ℕ}

private noncomputable def matrixOperator (A : Mat d) : HilbertVec d →L[ℝ] HilbertVec d :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A

private theorem matrixOperator_apply (A : Mat d) (v : Vec d) :
    matrixOperator A v.toHilbertVec = (matVecMul A v).toHilbertVec :=
  Matrix.toEuclideanCLM_toLp A v

private theorem matOpNorm_eq_norm (A : Mat d) : matOpNorm A = ‖matrixOperator A‖ := by
  have hb (v : Vec d) :
      vecEuclideanNorm (matVecMul A v) ≤ ‖matrixOperator A‖ * vecEuclideanNorm v := by
    simpa only [Vec.vecEuclideanNorm_eq_norm_toHilbertVec, matrixOperator_apply] using
      (matrixOperator A).le_opNorm v.toHilbertVec
  have hB : BddAbove ((fun v => vecEuclideanNorm (matVecMul A v)) ''
      {v | vecEuclideanNorm v ≤ 1}) := by
    refine ⟨‖matrixOperator A‖, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (hb v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hz : (0 : Vec d) ∈ {v | vecEuclideanNorm v ≤ 1} := by
    change vecEuclideanNorm 0 ≤ 1
    rw [vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact zero_le_one
  have hnon : 0 ≤ matOpNorm A := by
    have h := le_csSup hB ⟨0, hz, rfl⟩
    change vecEuclideanNorm (A *ᵥ 0) ≤ matOpNorm A at h
    rwa [Matrix.mulVec_zero, vecEuclideanNorm_eq_zero_iff.mpr rfl] at h
  apply le_antisymm
  · unfold matOpNorm
    refine csSup_le ⟨_, ⟨0, hz, rfl⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hb v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hnon
    intro w hw
    let v := w.toVec
    have hv : v.toHilbertVec = w := Vec.toHilbertVec_toVec _
    have hv' : vecEuclideanNorm v ≤ 1 := by rw [Vec.vecEuclideanNorm_eq_norm_toHilbertVec, hv, hw]
    rw [← hv, matrixOperator_apply, ← Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
    exact le_csSup hB ⟨v, hv', rfl⟩

theorem matOpNorm_nonnegative (A : Mat d) : 0 ≤ matOpNorm A := by
  rw [matOpNorm_eq_norm]
  exact norm_nonneg _

theorem vecEuclideanNorm_matVecMul_le (A : Mat d) (v : Vec d) :
    vecEuclideanNorm (matVecMul A v) ≤ matOpNorm A * vecEuclideanNorm v := by
  rw [matOpNorm_eq_norm]
  simpa only [Vec.vecEuclideanNorm_eq_norm_toHilbertVec, matrixOperator_apply] using
    (matrixOperator A).le_opNorm v.toHilbertVec

theorem matOpNorm_sub_le (A B : Mat d) : matOpNorm (A - B) ≤ matOpNorm A + matOpNorm B := by
  simp only [matOpNorm_eq_norm]
  have hsub : matrixOperator (A - B) = matrixOperator A - matrixOperator B := by
    exact Matrix.toEuclideanCLM.map_sub A B
  rw [hsub]
  exact norm_sub_le _ _

theorem continuous_matOpNorm : Continuous (matOpNorm (d := d)) := by
  have hc : Continuous (matrixOperator (d := d)) := by
    change Continuous (⇑(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)))
    exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  convert hc.norm using 1
  exact funext matOpNorm_eq_norm

end IsotropicDrift.Construction

end
