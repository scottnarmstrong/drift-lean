/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.CubeSineBasis
public import PDEFoundation.Sobolev.H1.Smooth
import IsotropicDrift.Foundations.NewtonGreen.Distribution
import PDEFoundation.Analysis.Newtonian.WeakType.EnergyWeak
import PDEFoundation.PDE.WeakDivergenceForm
import PDEFoundation.Geometry.AxisBox
public import PDEFoundation.Sobolev.Ch4.H10

/-! # Weak eigenvalue equation of the cube modes

Section 16 of an earlier version. Testing the classical mode
equation against supported approximants gives the Dirichlet form identity.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.CZ

open PDE

noncomputable section

variable {d : ℕ}

local notation "Q" => Extension.openCube

/-- The manuscript's open cube is an open bounded convex domain. -/
theorem isOpenBoundedConvexDomain_openCube (z : Vec d) (R : ℝ) :
    IsOpenBoundedConvexDomain (Q z (R / 2)) :=
  isOpenBoundedConvexDomain_axisBox (fun i => z i - R / 2) (fun i => z i + R / 2)

/-- Openness of the arbitrary-center cube with full side length R. -/
theorem isOpen_cube (z : Vec d) (R : ℝ) : IsOpen (Q z (R / 2)) :=
  (isOpenBoundedConvexDomain_openCube z R).isOpen

/-- The sine mode with its explicit representatives for the value and gradient. -/
@[expose] def cubeSineH10 (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d) :
    H10Function (Q z (R / 2)) :=
  Ch4Infra.ofMemH10 (isOpenBoundedConvexDomain_openCube z R).isOpen
    (H1Function.ofContDiffOnIsOpenBoundedConvexDomain (isOpenBoundedConvexDomain_openCube z R)
      ((cont_diff_cube_dirichlet_sine z R k.val).of_le (by simp)))
    (mem_h10_cube_dirichlet_sine z hR k.val)

/-- The graph representative retains the classical sine gradient pointwise. -/
theorem cubeSineH10_grad (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d) :
    (cubeSineH10 z hR k).grad = classicalGradient (cubeDirichletSine z R k.val) := rfl

/-- The graph representative retains the normalized sine mode pointwise. -/
theorem cubeSineH10_toFun (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d) :
    (cubeSineH10 z hR k).toFun = cubeDirichletSine z R k.val := rfl

private theorem integral_restrict_eq_of_support {U : Set (Vec d)} (hU : IsOpen U)
    {f : Vec d → ℝ} (hf : Function.support f ⊆ U) :
    (∫ x in U, f x) = ∫ x, f x := by
  rw [← integral_indicator hU.measurableSet, indicator_eq_self.mpr hf]

private theorem classical_sine_test (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d)
    (φ : WeakTestFunction (Q z (R / 2))) :
    (∫ x in Q z (R / 2), vecDot ((cubeSineH10 z hR k).grad x) (classicalGradient φ.toFun x)) =
      cubeDirichletEigenvalue R k.val * ∫ x in Q z (R / 2), (cubeSineH10 z hR k).toFun x * φ x := by
  let e := cubeDirichletSine z R k.val
  have hU := (isOpenBoundedConvexDomain_openCube z R).isOpen
  have hs₁ : Function.support (fun x =>
      vecDot (classicalGradient e x) (classicalGradient φ.toFun x)) ⊆ Q z (R / 2) := by
    intro x hx
    by_contra hn
    have hz : classicalGradient φ.toFun x = 0 := by
      funext i
      by_contra hi
      exact hn (φ.tsupport_subset (support_euclideanCoordDeriv_subset_tsupport i _ hi))
    apply hx
    change vecDot (classicalGradient e x) (classicalGradient φ.toFun x) = 0
    rw [hz]
    simp [vecDot]
  have hs₂ : Function.support (fun x => e x * φ x) ⊆ Q z (R / 2) := by
    intro x hx
    by_contra h
    apply hx
    change e x * φ x = 0
    rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport
      (fun hx => h (φ.tsupport_subset hx)), mul_zero]
  rw [cubeSineH10_grad, cubeSineH10_toFun, integral_restrict_eq_of_support hU hs₁,
    integral_restrict_eq_of_support hU hs₂]
  rw [PDE.NewtonWeakType.integral_vecDot_gradient_eq
      (cont_diff_cube_dirichlet_sine z R k.val) φ.contDiff φ.hasCompactSupport,
    NewtonGreen.integral_laplacian_pair (cont_diff_cube_dirichlet_sine z R k.val)
      φ.contDiff φ.hasCompactSupport, ← integral_neg]
  simp_rw [← neg_mul, neg_laplacian_cube_dirichlet_sine, mul_assoc]
  exact integral_const_mul _ _

/-- Weak Dirichlet eigenvalue identity against any representative in H¹₀ of the cube. -/
theorem integral_vecDot_cube_sine_grad (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d)
    (v : H10Function (Q z (R / 2))) :
    (∫ x in Q z (R / 2), vecDot ((cubeSineH10 z hR k).grad x) (v.grad x)) =
      cubeDirichletEigenvalue R k.val * ∫ x in Q z (R / 2), (cubeSineH10 z hR k).toFun x * v.toFun x := by
  let U := Q z (R / 2)
  let e := cubeSineH10 z hR k
  let lam := cubeDirichletEigenvalue R k.val
  let φ := v.toWeakTestFunction
  have hgrad := tendsto_setIntegral_vecDot_of_tendsto_coordinate_eLpNorm
    e.gradMemL2 (fun n => (φ n).grad_memVectorL2On) v.gradMemL2 v.tendsto_approx_grad
  have hval := (tendsto_setIntegral_mul_of_tendsto_eLpNorm e.memL2
    (fun n => (φ n).memL2On) v.memL2 v.tendsto_approx).const_mul lam
  refine tendsto_nhds_unique hgrad (hval.congr fun n => ?_)
  exact (classical_sine_test z hR k (φ n)).symm

end

end IsotropicDrift.Foundations.CZ
