/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.PDE.WeakDivergenceForm
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Analytic tools for the local current bounds

Passage from smooth tests in the repair ball to all zero-trace tests on a smaller open set,
and truncation of the quotient ramp of Section 13, to `[0, 1]`.
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra Asymptotics
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A flux that is solenoidal against the smooth tests of `W` is orthogonal to all zero-trace
gradients on an open subset `U` on which it is square integrable. -/
theorem installProfile_flux_test {U W : Set (Vec d)} (hUW : U ⊆ W) {J : Vec d → Vec d}
    (hJ : MemVectorL2On U J)
    (hsol : ∀ φ : WeakTestFunction W,
      ∫ x in W, vecDot (J x) (fun i => φ.partialDeriv i x) = 0)
    (v : H10Function U) :
    ∫ x in U, vecDot (J x) (v.grad x) = 0 := by
  let φ := v.toWeakTestFunction
  have hlim := tendsto_setIntegral_vecDot_of_tendsto_coordinate_eLpNorm hJ
    (fun n => (φ n).grad_memVectorL2On) v.gradMemL2 v.tendsto_approx_grad
  have hzero (n : ℕ) : ∫ x in U, vecDot (J x)
      (fun i => (φ n).partialDeriv i x) = 0 := by
    let ψ : WeakTestFunction W :=
      ⟨(φ n).toFun, (φ n).contDiff, (φ n).hasCompactSupport,
        (φ n).tsupport_subset.trans hUW⟩
    have hout (x : Vec d) (hx : x ∉ U) : vecDot (J x) (fun i => ψ.partialDeriv i x) = 0 := by
      have h0 : fderiv ℝ (φ n).toFun x = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h => hx ((φ n).tsupport_subset h))
      have h1 : (fun i => ψ.partialDeriv i x) = 0 := by
        funext i
        change fderiv ℝ (φ n).toFun x (basisVec i) = 0
        rw [h0]
        rfl
      rw [h1]
      simp [vecDot]
    have h := hsol ψ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hout x (fun h => hx (hUW h)))] at h
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout] at h
    exact h
  rw [show (fun n => ∫ x in U, vecDot (J x) ((φ n).grad x)) =
    (fun _ : ℕ => (0 : ℝ)) from funext fun n => hzero n] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Truncating a Lipschitz cutoff to `[0, 1]` keeps its plateau, support and Lipschitz
constant, and its gradient still vanishes a.e. where it did. -/
theorem installProfile_clamp {ξ : Vec d → ℝ} {L : ℝ} (hξ : EucLip L ξ) (hL : 0 ≤ L) :
    ∃ η : Vec d → ℝ, EucLip L η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      tsupport η ⊆ tsupport ξ ∧ (∀ x, ξ x = 1 → η x = 1) ∧
      (∀ x, vecEuclideanNorm (classicalGradient η x) ≤ L) ∧
      ∀ᵐ x ∂(volume : Measure (Vec d)),
        classicalGradient ξ x = 0 → classicalGradient η x = 0 := by
  let g : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hg (s t : ℝ) : |g s - g t| ≤ |s - t| :=
    calc
      |g s - g t| ≤ |min 1 s - min 1 t| := by
        simp only [g, max_comm (0 : ℝ)]
        exact abs_max_sub_max_le_abs _ _ _
      _ ≤ |s - t| :=
        (abs_min_sub_min_le_max 1 s 1 t).trans
          (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])
  have hη : EucLip L (fun x => g (ξ x)) := fun x y => (hg _ _).trans (hξ x y)
  refine ⟨fun x => g (ξ x), hη, fun x => ⟨le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩, ?_, fun x hx => ?_, fun x => ?_, ?_⟩
  · refine closure_mono fun x hx => ?_
    intro h0
    apply hx
    simp [g, h0]
  · simp [g, hx]
  · by_cases h : DifferentiableAt ℝ (fun x => g (ξ x)) x
    · exact hη.vecEuclideanNorm_classicalGradient_le hL h
    · have h0 : classicalGradient (fun y => g (ξ y)) x = 0 := by
        funext i
        rw [classicalGradient_apply, fderiv_zero_of_not_differentiableAt h]
        rfl
      rw [h0, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hL
  · filter_upwards [hξ.ae_differentiableAt hL] with x hx h0
    have hf : fderiv ℝ ξ x = 0 := by
      apply ContinuousLinearMap.coe_injective
      refine (Pi.basisFun ℝ (Fin d)).ext fun i => ?_
      have h := congrFun h0 i
      rw [classicalGradient_apply] at h
      rw [Pi.basisFun_apply]
      exact h
    have hd0 : HasFDerivAt ξ (0 : Vec d →L[ℝ] ℝ) x := hf ▸ hx.hasFDerivAt
    have hd1 : HasFDerivAt (fun y => g (ξ y)) (0 : Vec d →L[ℝ] ℝ) x := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd0 ⊢
      refine IsBigO.trans_isLittleO (IsBigO.of_bound 1
        (Filter.Eventually.of_forall fun h => ?_)) hd0
      simp only [zero_apply, sub_zero, one_mul, Real.norm_eq_abs]
      exact hg _ _
    funext i
    rw [classicalGradient_apply, hd1.fderiv]
    rfl

end IsotropicDrift.Construction

end
