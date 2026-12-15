/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.Truncation.WeightedNorm
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.RoughGradient.Algebra

/-!
# Pointwise comparisons for the patch gradient estimate

Near the identity the form `ξ ↦ ξ·cξ` controls `|ξ|`, and the source size
`|σ_c^{-1/2} F|` of Section 11 is dominated by the floor. Both are used
to convert the energy estimate into the form required by t.gradient at Section 11.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE Truncation Matrix

variable {d : ℕ}

/-- If `|(a - 1)ξ| ≤ |ξ|/8`, then `|ξ| ≤ 2 (ξ·aξ)^{1/2}`. -/
theorem patch_vecEuclideanNorm_le_formMagnitude {a : Mat d} (ha : OpNormLe (a - 1) (1 / 8))
    (v : Vec d) : vecEuclideanNorm v ≤ 2 * formMagnitude (symmPart a) v := by
  have hsub : matVecMul (a - 1) v = matVecMul a v - v := by
    change (a - 1) *ᵥ v = a *ᵥ v - v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have h1 : vecEuclideanNorm (matVecMul a v - v) ≤ 1 / 8 * vecEuclideanNorm v := hsub ▸ ha v
  have hdot : vecDot v (matVecMul a v) = vecNormSq v + vecDot v (matVecMul a v - v) := by
    simp only [vecDot, matVecMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, vecNormSq]
    ring_nf
  have hcs : |vecDot v (matVecMul a v - v)| ≤ vecEuclideanNorm v * vecEuclideanNorm (matVecMul a v - v) :=
    abs_vecDot_le_vecEuclideanNorm_mul _ _
  have hn := vecEuclideanNorm_nonneg v
  have hsq := vecEuclideanNorm_sq v
  have hq : 1 / 4 * vecEuclideanNorm v ^ 2 ≤ vecDot v (matVecMul (symmPart a) v) := by
    rw [vecDot_matVecMul_symmPart, hdot]
    have := neg_abs_le (vecDot v (matVecMul a v - v))
    nlinarith [mul_le_mul_of_nonneg_left h1 hn]
  have hF : 0 ≤ vecDot v (matVecMul (symmPart a) v) := (by positivity : (0:ℝ) ≤ 1 / 4 * _).trans hq
  have : vecEuclideanNorm v / 2 ≤ formMagnitude (symmPart a) v := by
    unfold formMagnitude
    apply Real.le_sqrt_of_sq_le
    nlinarith
  linarith

/-- On a set where the floor holds, the source size is at most `lam^{-1/2}|F|`. -/
theorem patch_sourceSize_le {A : Mat d} {lam : ℝ} (hlam : 0 < lam)
    (hfloor : ∀ v : Vec d, lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart A) v)) (F : Vec d) :
    Real.sqrt (vecDot F (matVecMul (symmPart A)⁻¹ F)) ≤ (Real.sqrt lam)⁻¹ * vecEuclideanNorm F :=
  fluxMagnitude_le hlam hfloor F

end IsotropicDrift.Foundations.PatchCore
