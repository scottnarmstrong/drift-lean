/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.Geometry.ConvexDomain
public import Mathlib.Analysis.Matrix.MeasurableSpace
import IsotropicDrift.Foundations.SobolevAdapt.ConvexProduct
import IsotropicDrift.Foundations.SobolevAdapt.ChainRule
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Local square integrability and testing of the adjoint flux

The passage to the Sobolev tests in Section 9.
-/

public section

open PDE Matrix MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open RoughDrift

private theorem matVecMul_transpose_bound {d : ℕ} {A : Mat d} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ v : Vec d, vecEuclideanNorm (matVecMul A v) ≤ M * vecEuclideanNorm v) (v : Vec d) :
    vecEuclideanNorm (matVecMul A.transpose v) ≤ M * vecEuclideanNorm v := by
  let w := matVecMul A.transpose v
  have hw : 0 ≤ vecEuclideanNorm w := vecEuclideanNorm_nonneg _
  by_cases hz : vecEuclideanNorm w = 0
  · change vecEuclideanNorm w ≤ _
    rw [hz]
    exact mul_nonneg hM (vecEuclideanNorm_nonneg _)
  have hpair : vecDot w w = vecDot (matVecMul A w) v := by
    change w ⬝ᵥ (A.transpose *ᵥ v) = (A *ᵥ w) ⬝ᵥ v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hsq : vecEuclideanNorm w ^ 2 ≤ M * vecEuclideanNorm w * vecEuclideanNorm v := by
    rw [vecEuclideanNorm_sq, vecNormSq, hpair]
    exact (le_abs_self _).trans ((abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (hA w) (vecEuclideanNorm_nonneg _)))
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hw (Ne.symm hz))
  calc
    _ = vecEuclideanNorm w ^ 2 := (pow_two _).symm
    _ ≤ M * vecEuclideanNorm w * vecEuclideanNorm v := hsq
    _ = _ := by ring

/-- The adjoint flux of an (H¹) function on a bounded convex patch is square
integrable under the coefficient and drift hypotheses of Section 9. -/
theorem memVectorL2On_adjoint_flux {d : ℕ} (hd : 3 ≤ d) {U : Set (Vec d)} {D : ℝ}
    (hU : IsOpenBoundedConvexDomain U) (hdiam : HasEuclideanDiameterLE U D) (hvol : 0 < volume U)
    (u : H1Function U) {A : Vec d → Mat d} {b : Vec d → Vec d}
    (hA : AEMeasurable A (volume.restrict U)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      vecEuclideanNorm (matVecMul (A x) v) ≤ M * vecEuclideanNorm v)
    (hb : MemDriftLpOn U b) :
    MemVectorL2On U (fun x => matVecMul (A x).transpose (u.grad x) + u.toFun x • b x) := by
  have ha : MemVectorL2On U (fun x => matVecMul (A x).transpose (u.grad x)) :=
    memVectorL2On_matVecMul_of_ae_operator_bound u.gradMemL2
      (fun i j => (Matrix.measurable_apply (i := j) (j := i)).comp_aemeasurable hA |>.aestronglyMeasurable)
      hM (hbound.mono fun _ hx => matVecMul_transpose_bound hM hx)
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_volumeOn
  have hv := SobolevAdapt.memLp_sobolevConjugate_two_of_convex hd hU hdiam hvol u
  rw [← PDE.sobolevTwoStar_coe_eq_ofReal_sobolevConjugate_two hd] at hv
  have htest := hv.mono_exponent (testExponent_lt_twoStar hd).le
  have := holderTriple_drift_test hd
  intro i
  have hbi : MemLp (fun x => b x i) (driftExponent d) (volume.restrict U) :=
    hb.2.mono ((continuous_apply i).comp_aestronglyMeasurable hb.1)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs (b x i), Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
        exact abs_apply_le_vecEuclideanNorm _ _)
  exact (ha i).add (htest.fun_mul hbi)

/-- Restrict the weak adjoint identity to a smaller set by reusing each smooth
test and its support, as in the local testing in Section 9. -/
theorem adjoint_flux_test_restrict {d : ℕ} {U V : Set (Vec d)} {F : Vec d → Vec d}
    (hU : MeasurableSet U) (hVU : V ⊆ U)
    (hsol : ∀ φ : WeakTestFunction U, ∫ x in U, vecDot (F x) (φ.grad x) = 0) :
    ∀ φ : WeakTestFunction V, ∫ x in V, vecDot (F x) (φ.grad x) = 0 := by
  intro φ
  let φU : WeakTestFunction U :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hVU⟩
  have he : (∫ x in U, vecDot (F x) (φ.grad x)) = ∫ x in V, vecDot (F x) (φ.grad x) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hVU
    intro x hx
    have hs : x ∉ tsupport φ.toFun := fun hxt => hx.2 (φ.tsupport_subset hxt)
    have hg : φ.grad x = 0 := by
      funext i
      rw [WeakTestFunction.grad_apply, WeakTestFunction.partialDeriv,
        fderiv_of_notMem_tsupport ℝ hs, _root_.zero_apply, Pi.zero_apply]
    simp only [hg, show ∀ v : Vec d, vecDot v 0 = 0 from dotProduct_zero]
  exact he.symm.trans (hsol φU)

/-- A constant shift preserves the weak gradient on a finite-volume domain. -/
theorem exists_h1_add_const {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (hfin : volume U ≠ ⊤) (u : H1Function U) (ε : ℝ) :
    ∃ v : H1Function U, v.toFun = (fun x => u.toFun x + ε) ∧ v.grad = u.grad := by
  have hL : LipschitzWith 1 (fun x : ℝ => x + ε) :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [dist_add_right, NNReal.coe_one, one_mul]
  let v := SobolevAdapt.compLipschitz hU u hL (Or.inr hfin)
  refine ⟨v, rfl, ?_⟩
  funext x i
  change deriv (fun z => z + ε) (u.toFun x) * u.grad x i = u.grad x i
  have hd : deriv (fun z : ℝ => z + ε) (u.toFun x) = 1 := by
    simpa only [id_eq] using ((hasDerivAt_id (u.toFun x)).add_const ε).deriv
  rw [hd, one_mul]

end IsotropicDrift.Foundations.HarnackCore

end
