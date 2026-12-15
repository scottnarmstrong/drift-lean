/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.LABlocks.OpNorm
public import IsotropicDrift.Foundations.Deficit.SignedField
public import PDEFoundation.Sobolev.ClassicalLaplacian
public import PDEFoundation.Sobolev.ClassicalGradient
public import PDEFoundation.Sobolev.Mean
import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.Deficit.FieldResponse
import IsotropicDrift.Foundations.ConstitutiveCore.InnerNormalization

/-!
# Conversions between `p.harmonic` and the harmonic clause of the claim (Section 10)

`p.harmonic` (`p_harmonic`) is stated with the second derivatives as a matrix, the normalizer `N`
through `vecAvgLpNorm`, and the coefficient `a`; the clause of the contraction claim uses
`fderiv (classicalGradient g)`, `√(⨍ ·)` and the transposed coefficient `deficitCoefficient`.
-/

public section

open MeasureTheory Set Matrix PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The transpose of an operator of norm at most `κ` has norm at most `κ`. -/
theorem opNormLe_transpose {A : Mat d} {κ : ℝ} (hκ : 0 ≤ κ) (hA : OpNormLe A κ) :
    OpNormLe Aᵀ κ := by
  intro v
  let u := Aᵀ *ᵥ v
  change vecEuclideanNorm u ≤ κ * vecEuclideanNorm v
  rcases (vecEuclideanNorm_nonneg u).eq_or_lt with hu | hu
  · rw [← hu]
    exact mul_nonneg hκ (vecEuclideanNorm_nonneg _)
  · have hdot : vecDot u u = vecDot (A *ᵥ u) v := by
      change u ⬝ᵥ (Aᵀ *ᵥ v) = (A *ᵥ u) ⬝ᵥ v
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    have hbound : vecEuclideanNorm u * vecEuclideanNorm u ≤
        (κ * vecEuclideanNorm v) * vecEuclideanNorm u := calc
      _ = vecDot u u := by rw [← sq, vecEuclideanNorm_sq, vecNormSq]
      _ = vecDot (A *ᵥ u) v := hdot
      _ ≤ vecEuclideanNorm (A *ᵥ u) * vecEuclideanNorm v :=
        (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul _ _)
      _ ≤ (κ * vecEuclideanNorm u) * vecEuclideanNorm v :=
        mul_le_mul_of_nonneg_right (hA u) (vecEuclideanNorm_nonneg _)
      _ = _ := by ring
    exact le_of_mul_le_mul_right hbound hu

/-- The second derivatives of a function that is smooth on an open set are the derivative of its
classical gradient. -/
theorem fderiv_classicalGradient_apply {g : Vec d → ℝ} {U : Set (Vec d)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {y : Vec d} (hy : y ∈ U) (v₀ : Vec d) :
    fderiv ℝ (classicalGradient g) y v₀ =
      (fun i j => euclideanCoordSecondDeriv i j g y) *ᵥ v₀ := by
  have hgd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ g z) U := hg.fderiv_of_isOpen hU (by simp)
  have hdiff (i : Fin d) : DifferentiableAt ℝ (euclideanCoordDeriv i g) y := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (euclideanCoordDeriv i g) U :=
      hgd.clm_apply contDiffOn_const
    exact (h1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  have hF : DifferentiableAt ℝ (classicalGradient g) y :=
    differentiableAt_pi.mpr hdiff
  ext i
  have hcomp : fderiv ℝ (classicalGradient g) y v₀ i =
      fderiv ℝ (euclideanCoordDeriv i g) y v₀ := by
    have h1 := (hasFDerivAt_pi'.mp hF.hasFDerivAt) i
    have h2 : HasFDerivAt (euclideanCoordDeriv i g)
        ((ContinuousLinearMap.proj i).comp (fderiv ℝ (classicalGradient g) y)) y := h1
    rw [h2.fderiv]
    rfl
  rw [hcomp]
  conv_lhs => rw [← sum_smul_basisVec v₀]
  simp only [map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, euclideanCoordSecondDeriv]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A bound on the matrix of second derivatives is a bound on the derivative of the gradient. -/
theorem norm_fderiv_classicalGradient_le {g : Vec d → ℝ} {U : Set (Vec d)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {y : Vec d} (hy : y ∈ U) {M : ℝ}
    (hM : OpNormLe (fun i j => euclideanCoordSecondDeriv i j g y) M) (v₀ : Vec d) :
    vecEuclideanNorm (fderiv ℝ (classicalGradient g) y v₀) ≤ M * vecEuclideanNorm v₀ := by
  rw [fderiv_classicalGradient_apply hU hg hy]
  exact hM v₀

/-- The normalizer `N` of `p.harmonic` is the square root of the average of the squared
gradient off the obstacle, as in the claim. -/
theorem vecAvgLpNorm_two_toReal_eq {V K : Set (Vec d)} (hV0 : 0 < volume V) (hVt : volume V ≠ ⊤)
    (hK : MeasurableSet K) {F : Vec d → Vec d}
    (hF : MemLp (fun x => vecEuclideanNorm (F x)) 2 (volume.restrict V)) :
    (vecAvgLpNorm 2 V (vecIndicator Kᶜ F)).toReal =
      Real.sqrt (integralAverage V (Kᶜ.indicator fun x => vecEuclideanNorm (F x) ^ 2)) := by
  let f : Vec d → ℝ := Kᶜ.indicator fun x => vecEuclideanNorm (F x)
  have hfm : MemLp f 2 (volume.restrict V) := hF.indicator hK.compl
  have hfun : (fun x => vecEuclideanNorm (vecIndicator Kᶜ F x)) = fun x => |f x| := by
    funext x
    by_cases hx : x ∈ Kᶜ
    · simp only [vecIndicator, f, hx, ↓reduceIte, indicator_of_mem hx,
        abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    · simp only [vecIndicator, f, hx, ↓reduceIte, indicator_of_notMem hx, abs_zero]
      exact vecEuclideanNorm_eq_zero_iff.mpr rfl
  have hvol : 0 < (volume V).toReal := ENNReal.toReal_pos hV0.ne' hVt
  have hint : ∫ x in V, f x ^ 2 = ∫ x in V, (Kᶜ.indicator fun x => vecEuclideanNorm (F x) ^ 2) x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Kᶜ
    · simp only [f, indicator_of_mem hx]
    · simp only [f, indicator_of_notMem hx]
      norm_num
  unfold vecAvgLpNorm
  rw [hfun, Foundations.ConstitutiveCore.avgLpNorm_two_abs_eq_ofReal_sqrt_div hfm hV0 hVt,
    ENNReal.toReal_ofReal (by positivity), hint, integralAverage, Measure.real,
    Real.sqrt_mul (inv_nonneg.mpr hvol.le), Real.sqrt_inv, div_eq_inv_mul]

end IsotropicDrift.Construction

end
