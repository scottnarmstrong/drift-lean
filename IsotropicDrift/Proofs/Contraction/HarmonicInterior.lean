/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.HarmonicMeanValueLocal
public import PDEFoundation.Sobolev.H1.MeanEnergy
import PDEFoundation.PDE.HarmonicLinfty
import PDEFoundation.PDE.HarmonicDerivativeBounds
import PDEFoundation.Geometry.EuclideanBall.Interior

/-! # Interior gradient and Hessian estimates for harmonic replacements

The input is the normalized gradient energy on the replacement ball.
The smaller balls provide buffers for the first derivative estimate and
the estimate on derivatives of the harmonic gradient.
-/

public section

open PDE MeasureTheory
open scoped ContDiff

namespace IsotropicDrift.Proofs.Contraction

variable {d : ℕ}

private theorem norm_le_of_coords (v : Vec d) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, |v i| ≤ B) :
    vecEuclideanNorm v ≤ Real.sqrt d * B := by
  apply (vecEuclideanNorm_le_sqrt_natCast_mul_norm v).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (pi_norm_le_iff_of_nonneg hB).mpr fun i => by
    simpa only [Real.norm_eq_abs] using h i

/-- Gradient and Hessian bounds at the radii required by the Claim. -/
theorem exists_harmonic_interior_bounds (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Vec d) {s : ℝ}, 0 < s → ∀ (g : Vec d → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) g (euclideanBall w (4 * s)) →
      (∀ x ∈ euclideanBall w (4 * s), euclideanCoordLaplacian g x = 0) →
      MemVectorL2On (euclideanBall w (4 * s)) (classicalGradient g) →
      let N := Real.sqrt (integralAverage (euclideanBall w (4 * s))
        (fun x => vecNormSq (classicalGradient g x)))
      (∀ x ∈ euclideanBall w (1.51 * s), vecEuclideanNorm (classicalGradient g x) ≤ C * N) ∧
      ∀ x ∈ euclideanBall w s, ∀ v : Vec d,
        vecEuclideanNorm (fderiv ℝ (classicalGradient g) x v) ≤
          C * s⁻¹ * N * vecEuclideanNorm v := by
  let A := (2 : ℝ) ^ d
  let K := harmonicKernelDerivConst d
  have hK : 0 ≤ K := harmonicKernelDerivConst_nonneg
  refine ⟨Real.sqrt d * A + Real.sqrt d * ((d : ℝ) * (4 * K * A)),
    by positivity, ?_⟩
  intro w s hs g hg hharm hmem N
  let U := euclideanBall w (4 * s)
  have hU := isOpen_euclideanBall w (4 * s)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hcoord (i : Fin d) := contDiffOn_euclideanCoordDeriv_and_harmonic hU hg hharm i
  have hpoint (x : Vec d) (hx : x ∈ euclideanClosedBall w (4 * s / 2)) (i : Fin d) :
      |classicalGradient g x i| ≤ A * N := by
    have hi : IntegrableOn (fun y => euclideanCoordDeriv i g y ^ 2) U :=
      MemLp.integrable_sq (hmem i)
    have hbound := abs_harmonic_le_pow_mul_sqrt_integralAverage_sq hd (by positivity)
      (hcoord i).1 (hcoord i).2 hi hx
    have hsq : integralAverage U (fun y => euclideanCoordDeriv i g y ^ 2) ≤
        integralAverage U (fun y => vecNormSq (classicalGradient g y)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ENNReal.toReal_nonneg)
      exact integral_mono_ae hi (integrableOn_vecNormSq_of_memVectorL2On hmem)
        (Filter.Eventually.of_forall fun y => sq_apply_le_vecNormSq (classicalGradient g y) i)
    exact hbound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (by positivity))
  have hC₁ : Real.sqrt d * A ≤ Real.sqrt d * A + Real.sqrt d * ((d : ℝ) * (4 * K * A)) :=
    le_add_of_nonneg_right (by positivity)
  constructor
  · intro x hx
    have hx' : x ∈ euclideanClosedBall w (4 * s / 2) := by
      apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
      have := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hx
      linarith only [this, hs]
    exact (norm_le_of_coords _ (by positivity) (hpoint x hx')).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC₁ hN)
  · intro x hx v
    have hxnorm := (mem_euclideanBall_iff_vecEuclideanNorm_lt hs).mp hx
    have hsub : euclideanBall x (s / 2) ⊆ U :=
      euclideanBall_subset_of_center_norm_add_le (by positivity) (by positivity)
        (by linarith only [hxnorm, hs])
    have hxU : x ∈ U := hsub (center_mem_euclideanBall x (by positivity))
    have hdiff (i : Fin d) : DifferentiableAt ℝ (euclideanCoordDeriv i g) x :=
      ((hcoord i).1.differentiableOn (by simp) x hxU).differentiableAt (hU.mem_nhds hxU)
    have hderiv (i : Fin d) :
        fderiv ℝ (classicalGradient g) x v i = fderiv ℝ (euclideanCoordDeriv i g) x v := by
      have h := (hasFDerivAt_pi.mpr fun i => (hdiff i).hasFDerivAt)
      exact congrFun (congrArg (fun L : Vec d →L[ℝ] Vec d => L v) h.fderiv) i
    have hsecond (i j : Fin d) :
        |euclideanCoordDeriv j (euclideanCoordDeriv i g) x| ≤ 4 * K * A * s⁻¹ * N := by
      have hcoordBound (y : Vec d) (hy : y ∈ euclideanBall x (s / 4)) :
          |euclideanCoordDeriv i g y| ≤ A * N := by
        apply hpoint y _ i
        apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
        have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hy
        have htri : vecEuclideanNorm (y - w) ≤
            vecEuclideanNorm (y - x) + vecEuclideanNorm (x - w) := by
          rw [show y - w = (y - x) + (x - w) by abel]
          exact vecEuclideanNorm_add_le _ _
        linarith only [hxnorm, hy', htri, hs]
      calc
        _ ≤ K / (s / 4) * (A * N) :=
          abs_euclideanCoordDeriv_le_of_harmonicOn hd ((hcoord i).1.mono hsub)
            (fun y hy => (hcoord i).2 y (hsub hy)) (by positivity)
            (by linarith only [hs]) hcoordBound j
        _ = _ := by field_simp
    let B := 4 * K * A * s⁻¹ * N
    have hB : 0 ≤ B := by positivity
    have hcoordV (i : Fin d) :
        |fderiv ℝ (classicalGradient g) x v i| ≤ (d : ℝ) * (B * vecEuclideanNorm v) := by
      rw [hderiv, fderiv_apply_eq_vecDot_classicalGradient, vecDot]
      calc
        _ ≤ ∑ j : Fin d, |classicalGradient (euclideanCoordDeriv i g) x j * v j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, B * vecEuclideanNorm v := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul (hsecond i j) (abs_apply_le_vecEuclideanNorm v j)
            (abs_nonneg _) hB
        _ = _ := by simp
    have hA : 0 ≤ Real.sqrt d * A := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by norm_num) _)
    calc
      _ ≤ Real.sqrt d * ((d : ℝ) * (B * vecEuclideanNorm v)) :=
        norm_le_of_coords _ (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg hB (vecEuclideanNorm_nonneg _))) hcoordV
      _ = (Real.sqrt d * ((d : ℝ) * (4 * K * A))) * s⁻¹ * N * vecEuclideanNorm v := by
        dsimp only [B]
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA)
              (inv_nonneg.mpr hs.le)) hN) (vecEuclideanNorm_nonneg _)

end IsotropicDrift.Proofs.Contraction

end
