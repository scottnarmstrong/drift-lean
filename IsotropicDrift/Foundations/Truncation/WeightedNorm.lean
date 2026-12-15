/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import IsotropicDrift.Foundations.LABlocks.SupDot
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Weighted Euclidean magnitudes

The two quadratic-form magnitudes in the truncation energy estimate,
with their pointwise Cauchy–Schwarz inequality.
-/

public section

namespace IsotropicDrift.Foundations.Truncation

open PDE Matrix

/-- The magnitude associated to the quadratic form of a matrix. -/
@[expose] noncomputable def formMagnitude {d : ℕ} (s : Mat d) (v : Vec d) : ℝ :=
  Real.sqrt (vecDot v (matVecMul s v))

/-- The flux magnitude associated to the inverse of the symmetric part. -/
@[expose] noncomputable def fluxMagnitude {d : ℕ} (a : Mat d) (F : Vec d) : ℝ :=
  formMagnitude (symmPart a)⁻¹ F

/-- Cauchy–Schwarz applied to a flux and a gradient in dual matrix norms. -/
theorem abs_vecDot_le_formMagnitude {d : ℕ} {s : Mat d} (hs : s.PosDef) (F v : Vec d) :
    |vecDot F v| ≤ formMagnitude s⁻¹ F * formMagnitude s v := by
  classical
  let w := s⁻¹ *ᵥ F
  have hsw : s *ᵥ w = F := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv s
      ((Matrix.isUnit_iff_isUnit_det s).mp hs.isUnit), Matrix.one_mulVec]
  have hsym : sᵀ = s := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hs.isHermitian.eq
  have hpair : w ⬝ᵥ (s *ᵥ v) = F ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hsw]
  have hq : w ⬝ᵥ (s *ᵥ w) = F ⬝ᵥ (s⁻¹ *ᵥ F) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hsw]
  have hF : 0 ≤ F ⬝ᵥ (s⁻¹ *ᵥ F) := by
    rw [← hq]
    simpa only [star_trivial] using hs.posSemidef.dotProduct_mulVec_nonneg w
  have hsq := sq_dot_mulVec_le hs w v
  rw [hpair, hq] at hsq
  change |F ⬝ᵥ v| ≤ Real.sqrt (F ⬝ᵥ (s⁻¹ *ᵥ F)) * Real.sqrt (v ⬝ᵥ (s *ᵥ v))
  rw [← Real.sqrt_mul hF, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- A coercive quadratic form controls the plain Euclidean magnitude. -/
theorem sqrt_mul_vecEuclideanNorm_le_formMagnitude {d : ℕ} {s : Mat d} {c : ℝ}
    (hc : 0 ≤ c) (v : Vec d) (hell : c * vecNormSq v ≤ vecDot v (matVecMul s v)) :
    Real.sqrt c * vecEuclideanNorm v ≤ formMagnitude s v := by
  rw [vecEuclideanNorm, formMagnitude, ← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt hell

end IsotropicDrift.Foundations.Truncation
