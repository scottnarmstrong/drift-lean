/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.MatrixPerturbation
public import PDEFoundation.Ambient.CoefficientField
public import PDEFoundation.Geometry.ConvexDomain
public import PDEFoundation.Sobolev.Mean
import PDEFoundation.FunctionalInequalities.Campanato.Right

/-!
# Scalar coefficients for the Neumann interior estimate

A scalar coefficient in the interval from (1) to
(1+eta) has that ellipticity and varies from its matrix average
in operator norm by at most (eta).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem vecDot_scalarIdentity {d : ℕ} (k : ℝ) (v : Vec d) :
    vecDot v (matVecMul (k • (1 : Mat d)) v) = k * vecNormSq v := by
  change vecDot v ((k • (1 : Mat d)).mulVec v) = _
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [vecDot, vecNormSq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Positive scalar multiples of the identity use the scalar as their
lower and upper ellipticity constants. -/
theorem isEllipticMatrix_scalarIdentity {d : ℕ} {k L : ℝ} (hk : 1 ≤ k) (hL : k ≤ L) :
    IsEllipticMatrix 1 L (k • (1 : Mat d)) := by
  have hp : 0 < k := zero_lt_one.trans_le hk
  refine ⟨zero_lt_one, hk.trans hL, ?_, ?_⟩
  · intro v
    rw [vecDot_scalarIdentity, one_mul]
    exact le_mul_of_one_le_left (vecNormSq_nonneg _) hk
  · intro v
    rw [nonsing_inv_smul k hp.ne' (by simp : IsUnit ((1 : Mat d).det)), inv_one,
      vecDot_scalarIdentity]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hp.trans_le hL) hp).mpr hL) (vecNormSq_nonneg _)

/-- The operator-norm perturbation for scalar identity matrices is
controlled by the absolute scalar difference. -/
theorem isMatrixPerturbationLE_scalarIdentity {d : ℕ} {a b δ : ℝ} (h : |a - b| ≤ δ) :
    IsMatrixPerturbationLE δ (a • (1 : Mat d)) (b • (1 : Mat d)) := by
  intro v
  change vecEuclideanNorm (((a • (1 : Mat d)) - b • (1 : Mat d)).mulVec v) ≤ δ * vecEuclideanNorm v
  rw [← sub_smul, Matrix.smul_mulVec, Matrix.one_mulVec, vecEuclideanNorm_smul]
  exact mul_le_mul_of_nonneg_right h (vecEuclideanNorm_nonneg _)

/-- The coefficient average on a finite positive-volume domain retains
the scalar-identity form and lies in the same interval. -/
theorem average_scalarIdentity_range {d : ℕ} {U : Set (Vec d)} (hU : MeasurableSet U)
    (hp : 0 < volume U) (hf : volume U ≠ ⊤) {k : Vec d → ℝ} {η : ℝ}
    (hk : IntegrableOn k U) (hb : ∀ x ∈ U, 1 ≤ k x ∧ k x ≤ 1 + η) :
    let a : CoeffField d := fun x => k x • (1 : Mat d)
    let a₀ : Mat d := fun i j => integralAverage U (fun x => a x i j)
    a₀ = integralAverage U k • (1 : Mat d) ∧
      1 ≤ integralAverage U k ∧ integralAverage U k ≤ 1 + η := by
  dsimp only
  refine ⟨?_, ?_, CampanatoProof.integralAverage_le_const hU hk hp hf (fun x hx => (hb x hx).2)⟩
  · ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, integralAverage, integral_mul_const]
    ring
  · have h := setIntegral_mono_on (integrableOn_const (C := (1 : ℝ)) hf) hk hU (fun x hx => (hb x hx).1)
    rw [setIntegral_const, smul_eq_mul, mul_one] at h
    have h₀ : 0 < (volume U).toReal := ENNReal.toReal_pos hp.ne' hf
    change 1 ≤ ((volume U).toReal)⁻¹ * ∫ x in U, k x
    exact (le_inv_mul_iff₀ h₀).mpr (by rw [mul_one]; exact h)

end IsotropicDrift.Foundations.Bogovskii
