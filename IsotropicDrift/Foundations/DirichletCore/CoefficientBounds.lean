/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.RoughGradient.Algebra
import PDEFoundation.Ambient.MatrixPerturbation
import PDEFoundation.Ambient.EllipticNormalization

/-!
# Coefficient bounds away from the plateaux

The paper, Section 15.
-/

public section

open PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

private theorem three_mul_sqrt_ge_of_sq_bound {r q : ℝ} (hr : 0 ≤ r)
    (h : (15 / 16 : ℝ) * r ^ 2 ≤ q) :
    (33 / 16 : ℝ) * r ≤ 3 * Real.sqrt q := by
  have hq : 0 ≤ q := (mul_nonneg (by norm_num) (sq_nonneg r)).trans h
  have hroot := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 15 / 16), Real.sqrt_sq hr] at hroot
  have hl : (3 / 4 : ℝ) ≤ Real.sqrt (15 / 16) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have hlow := mul_le_mul_of_nonneg_right hl hr
  linarith only [hroot, hlow, hr, hq]

/-- The off-plateau coefficient inequalities in Section 15, following from
the coefficient closeness of t.structure(ii). The square root of the symmetric
quadratic form is the Euclidean magnitude of the weighted gradient. -/
theorem coefficient_off_plateaux {a : Mat d} {K : DimensionalConstants d}
    (ha : OpNormLe (a - 1) K.cEff) :
    (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul a v) ≤
      3 * Real.sqrt (vecDot v (matVecMul (symmPart a) v))) ∧
      OpNormLe (symmPart a) 2 := by
  have hp : IsMatrixPerturbationLE (1 / 16) a 1 :=
    fun v => (ha v).trans (mul_le_mul_of_nonneg_right K.cEff_le (vecEuclideanNorm_nonneg _))
  have hA (v : Vec d) : vecEuclideanNorm (matVecMul a v) ≤ (17 / 16 : ℝ) * vecEuclideanNorm v := by
    have h := vecEuclideanNorm_matVecMul_le_one_add_delta_mul_of_isMatrixPerturbationLE hp v
    convert h using 1
    ring
  have ht := RoughGradient.vecEuclideanNorm_matVecMul_transpose_le
    (by norm_num : (0 : ℝ) ≤ 17 / 16) hA
  constructor
  · intro v
    have hpv := one_sub_delta_mul_vecNormSq_le_vecDot_matVecMul_of_isMatrixPerturbationLE hp v
    have hq : (15 / 16 : ℝ) * vecEuclideanNorm v ^ 2 ≤ vecDot v (matVecMul (symmPart a) v) := by
      rw [vecEuclideanNorm_sq, vecDot_symmPart_matVecMul]
      convert hpv using 1
      ring
    calc
      _ ≤ vecEuclideanNorm v + (17 / 16 : ℝ) * vecEuclideanNorm v := add_le_add_right (hA v) _
      _ = (33 / 16 : ℝ) * vecEuclideanNorm v := by ring
      _ ≤ _ := three_mul_sqrt_ge_of_sq_bound (vecEuclideanNorm_nonneg _) hq
  · intro v
    have hs : matVecMul (symmPart a) v =
        (1 / 2 : ℝ) • (matVecMul a v + matVecMul a.transpose v) := by
      rw [symmPart_eq_smul_add_transpose]
      exact (Matrix.smul_mulVec _ _ _).trans (congrArg ((1 / 2 : ℝ) • ·) (Matrix.add_mulVec _ _ _))
    rw [hs, vecEuclideanNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := (vecEuclideanNorm_add_le (matVecMul a v) (matVecMul a.transpose v)).trans
      (add_le_add (hA v) (ht v))
    calc
      _ ≤ (1 / 2 : ℝ) * ((17 / 16 : ℝ) * vecEuclideanNorm v +
          (17 / 16 : ℝ) * vecEuclideanNorm v) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ 2 * vecEuclideanNorm v := by linarith only [vecEuclideanNorm_nonneg v]

/-- The density floor in Section 15 follows from positivity and the
reciprocal-density bound in t.structure(ii). -/
theorem inv_le_density_of_add_inv_le {ρ B : ℝ} (hρ : 0 < ρ) (h : ρ + ρ⁻¹ ≤ B) :
    B⁻¹ ≤ ρ := by
  have hb : ρ⁻¹ ≤ B := le_trans (le_add_of_nonneg_left hρ.le) h
  have hB := (inv_pos.mpr hρ).trans_le hb
  rw [← inv_inv ρ]
  exact inv_anti₀ (inv_pos.mpr hρ) hb

end IsotropicDrift.Foundations.DirichletCore
