/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.Geometry.EuclideanBall.Basic
public import PDEFoundation.Ambient.MatrixPerturbation
public import PDEFoundation.Sobolev.ClassicalGradient
public import PDEFoundation.Sobolev.ClassicalLaplacian
public import PDEFoundation.Sobolev.Mean
import PDEFoundation.PDE.HarmonicReplacement
import PDEFoundation.PDE.HarmonicWeylRepresentative
import PDEFoundation.PDE.PerturbationEnergy
import PDEFoundation.Sobolev.ClassicalOnOpenWeakGradient
import PDEFoundation.Sobolev.WeakDerivative.Congruence
import PDEFoundation.Sobolev.H1.MeanEnergy

/-! # Harmonic replacement for an obstacle-free coefficient

The zero-boundary difference is controlled by testing the perturbation of the
Laplacian. See Section 10.
-/

public section

open PDE MeasureTheory
open scoped ContDiff

namespace IsotropicDrift.Proofs.Contraction

variable {d : ℕ}

private theorem weakHarmonic_of_h10 {U : Set (Vec d)} (hU : IsOpen U)
    (u : H1Function U)
    (hu : ∀ φ : H10Function U, ∫ x in U, vecDot (u.grad x) (φ.grad x) = 0) :
    IsWeakDivergenceFormSolutionOn (fun _ => (1 : Mat d)) U u 0 0 := by
  intro φ
  have hφ := hu (H10Function.ofContDiff hU φ.contDiff φ.hasCompactSupport φ.tsupport_subset)
  have hOne (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v
  have hTest := integrableOn_vecDot_of_memVectorL2On u.gradMemL2 φ.grad_memVectorL2On
  refine ⟨⟨?_, by simp, by simp [vecDot]⟩, ?_⟩
  · simpa only [hOne] using hTest
  · have hZero (v : Vec d) : vecDot 0 v = 0 := by simp [vecDot]
    have hgrad (x : Vec d) :
        (H10Function.ofContDiff hU φ.contDiff φ.hasCompactSupport φ.tsupport_subset).grad x =
          φ.grad x := rfl
    simpa only [hOne, Pi.zero_apply, zero_mul, hZero, integral_zero, sub_zero, hgrad] using hφ

private theorem classicalGradient_ae_eq {U : Set (Vec d)} (hU : IsOpen U)
    (u : H1Function U) {g : Vec d → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hae : g =ᵐ[volumeOn U] u.toFun) :
    classicalGradient g =ᵐ[volumeOn U] u.grad := by
  have hg₁ : ContDiffOn ℝ 1 g U := hg.of_le (by simp)
  have hc := HasWeakGradientOn.of_contDiffOn hU hg₁
  have hLoc {f : Vec d → ℝ} (hf : MemLp f 2 (volumeOn U)) :
      LocallyIntegrableOn f U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num))
  have hcoord (i : Fin d) :
      (fun x => classicalGradient g x i) =ᵐ[volumeOn U] fun x => u.grad x i := by
    have hcont : ContinuousOn (fun x => classicalGradient g x i) U :=
      (hg₁.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).clm_apply
        (g := fun _ => basisVec i) continuousOn_const |>.congr (fun x hx => by
          change classicalGradient g x i = fderivWithin ℝ g U x (basisVec i)
          rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hx)
            (hg₁.differentiableOn one_ne_zero x hx |>.differentiableAt (hU.mem_nhds hx))]
          rfl)
    exact HasWeakPartialDerivOn.ae_eq_of_ae_eq_value hU
      (hLoc ((memLp_congr_ae hae).mpr u.memL2)) (hLoc u.memL2)
      (hcont.locallyIntegrableOn hU.measurableSet) (hLoc (u.gradMemL2 i))
      hae (hc i) (u.hasWeakGradient i)
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  exact funext hx

/-- Smooth harmonic replacement on a round ball, with the original normalized
gradient energy bounding the harmonic energy and the perturbation error. -/
theorem exists_smooth_harmonic_replacement (hd : 0 < d) {w : Vec d} {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) {a : CoeffField d}
    (u : H1Function (euclideanBall w R))
    (ha : ∀ i j, AEMeasurable (fun x => a x i j) (volumeOn (euclideanBall w R)))
    (hclose : ∀ᵐ x ∂volumeOn (euclideanBall w R), IsMatrixPerturbationLE δ (a x) 1)
    (hsol : IsWeakDivergenceFormSolutionOn a (euclideanBall w R) u 0 0) :
    ∃ g : Vec d → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) g (euclideanBall w R) ∧
      (∀ x ∈ euclideanBall w R, euclideanCoordLaplacian g x = 0) ∧
      MemVectorL2On (euclideanBall w R) (classicalGradient g) ∧
      integralAverage (euclideanBall w R) (fun x => vecNormSq (classicalGradient g x)) ≤
        integralAverage (euclideanBall w R) (fun x => vecNormSq (u.grad x)) ∧
      Real.sqrt (integralAverage (euclideanBall w R)
        (fun x => vecNormSq (u.grad x - classicalGradient g x))) ≤
        δ * Real.sqrt (integralAverage (euclideanBall w R) (fun x => vecNormSq (u.grad x))) := by
  let U := euclideanBall w R
  have hU := isOpen_euclideanBall w R
  obtain ⟨h, e, _, hgrad, horth, henergy⟩ := exists_harmonicReplacement_on_euclideanBall hd hR u
  obtain ⟨g, hg, hgH, hgeq, _⟩ :=
    exists_harmonicWeylRepresentative hd hR h (weakHarmonic_of_h10 hU h horth)
  have hae := classicalGradient_ae_eq hU h hg hgeq
  have hmem : MemVectorL2On U (classicalGradient g) :=
    fun i => (memLp_congr_ae (hae.mono fun _ hx => congrFun hx i)).mpr (h.gradMemL2 i)
  refine ⟨g, hg, hgH, hmem, ?_, ?_⟩
  · rw [integralAverage_congr_ae (hae.mono fun _ hx => congrArg vecNormSq hx)]
    exact mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr ENNReal.toReal_nonneg)
  · have hdiff : (fun x => u.grad x - classicalGradient g x) =ᵐ[volumeOn U] e.grad := by
      filter_upwards [hae] with x hx
      rw [hx, hgrad]
      exact sub_sub_cancel _ _
    rw [integralAverage_congr_ae (hdiff.mono fun _ hx => congrArg vecNormSq hx)]
    simpa only [Pi.zero_apply, vecNormSq, vecDot, zero_mul, Finset.sum_const_zero,
      integralAverage, integral_zero, mul_zero, Real.sqrt_zero, add_zero, U] using sqrt_integralAverage_vecNormSq_replacement_error_le hδ
      ha hclose (F := 0) (fun _ => MemLp.zero) hsol e (by simpa only [hgrad] using horth e)

end IsotropicDrift.Proofs.Contraction

end
