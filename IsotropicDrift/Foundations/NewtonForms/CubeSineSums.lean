/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.CubeSineBasis
public import IsotropicDrift.Foundations.CZ.CubeSineExpansion
public import IsotropicDrift.Foundations.RoughDrift.Graph
import PDEFoundation.Sobolev.H1.GraphPairing
import IsotropicDrift.Foundations.NewtonForms.HessianLaplacian

/-! # Finite sine sums on a cube

Smooth finite combinations of the Dirichlet sine modes of the cube of full
side `R` centred at `z`: their Laplacian, the `L²` identity between Hessian and
Laplacian, and their gradient classes. These are the approximants behind the
sine-series estimates of Sections 11 (the proof of the constitutive estimate)
and 15 (`Poisson solutions`).
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace IsotropicDrift.Foundations.NewtonForms

open PDE CZ RoughDrift

noncomputable section

variable {d : ℕ}

local notation "Q" => Extension.openCube

/-- The finite sine sum with coefficients `c` over the index set `s`. -/
@[expose] def cubeSineSum (z : Vec d) (R : ℝ) (c : CubeSineIndex d → ℝ)
    (s : Finset (CubeSineIndex d)) (x : Vec d) : ℝ :=
  ∑ k ∈ s, c k * cubeDirichletSine z R k.val x

/-- Finite sine sums are smooth on the whole space. -/
theorem contDiff_cubeSineSum (z : Vec d) (R : ℝ) (c : CubeSineIndex d → ℝ)
    (s : Finset (CubeSineIndex d)) : ContDiff ℝ (⊤ : ℕ∞) (cubeSineSum z R c s) :=
  ContDiff.sum fun k _ => contDiff_const.mul (cont_diff_cube_dirichlet_sine z R k.val)

private theorem coordDeriv_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {f : ι → Vec d → ℝ}
    (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) (i : Fin d) :
    euclideanCoordDeriv i (fun x => ∑ k ∈ s, c k * f k x) =
      fun x => ∑ k ∈ s, c k * euclideanCoordDeriv i (f k) x := by
  funext x
  have hd (k : ι) : DifferentiableAt ℝ (f k) x := (hf k).differentiable (by simp) x
  unfold euclideanCoordDeriv
  rw [fderiv_fun_sum fun k _ => (hd k).const_mul (c k), sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_const_mul (hd k), smul_apply, smul_eq_mul]

/-- The first coordinate derivative of a finite sine sum is taken termwise. -/
theorem coordDeriv_cubeSineSum (z : Vec d) (R : ℝ) (c : CubeSineIndex d → ℝ)
    (s : Finset (CubeSineIndex d)) (i : Fin d) (x : Vec d) :
    euclideanCoordDeriv i (cubeSineSum z R c s) x =
      ∑ k ∈ s, c k * euclideanCoordDeriv i (cubeDirichletSine z R k.val) x :=
  congrFun (coordDeriv_sum s c (fun k : CubeSineIndex d =>
    cont_diff_cube_dirichlet_sine z R k.val) i) x

/-- The Laplacian of a finite sine sum multiplies each mode by minus its eigenvalue. -/
theorem laplacian_cubeSineSum (z : Vec d) (R : ℝ) (c : CubeSineIndex d → ℝ)
    (s : Finset (CubeSineIndex d)) (x : Vec d) :
    euclideanCoordLaplacian (cubeSineSum z R c s) x =
      -∑ k ∈ s, c k * cubeDirichletEigenvalue R k.val * cubeDirichletSine z R k.val x := by
  have hsm (k : CubeSineIndex d) := cont_diff_cube_dirichlet_sine z R k.val
  have h (i : Fin d) : euclideanCoordSecondDeriv i i (cubeSineSum z R c s) x =
      ∑ k ∈ s, c k * euclideanCoordSecondDeriv i i (cubeDirichletSine z R k.val) x := by
    change euclideanCoordDeriv i (euclideanCoordDeriv i (cubeSineSum z R c s)) x = _
    rw [show cubeSineSum z R c s =
        fun y => ∑ k ∈ s, c k * cubeDirichletSine z R k.val y from rfl,
      coordDeriv_sum s c hsm i,
      coordDeriv_sum s c (fun k => contDiff_euclideanCoordDeriv (hsm k) i) i]
    rfl
  unfold euclideanCoordLaplacian
  simp_rw [h]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := neg_laplacian_cube_dirichlet_sine z R k.val x
  unfold euclideanCoordLaplacian at hk
  rw [← Finset.mul_sum, show (∑ i, euclideanCoordSecondDeriv i i (cubeDirichletSine z R k.val) x) =
    -(cubeDirichletEigenvalue R k.val * cubeDirichletSine z R k.val x) by rw [← hk, neg_neg]]
  ring

/-- The open cube agrees almost everywhere with the closed box, as an integration domain. -/
theorem volumeOn_openCube_eq_Icc (z : Vec d) (R : ℝ) :
    volumeOn (Q z (R / 2)) =
      volume.restrict (Icc (fun i => z i - R / 2) (fun i => z i + R / 2)) := by
  unfold volumeOn
  refine Measure.restrict_congr_set ?_
  unfold Extension.openCube Homogenization.Box
  exact Measure.univ_pi_Ioo_ae_eq_Icc

/-- On the cube the Hessian of a finite sine sum has the same square integral as its
Laplacian. -/
theorem integral_sum_sq_secondDeriv_cubeSineSum (z : Vec d) {R : ℝ} (hR : 0 < R)
    (c : CubeSineIndex d → ℝ) (s : Finset (CubeSineIndex d)) :
    (∫ x in Q z (R / 2), ∑ i, ∑ j,
        euclideanCoordSecondDeriv i j (cubeSineSum z R c s) x ^ 2) =
      ∫ x in Q z (R / 2), euclideanCoordLaplacian (cubeSineSum z R c s) x ^ 2 := by
  have he := volumeOn_openCube_eq_Icc z R
  unfold volumeOn at he
  rw [he]
  refine setIntegral_Icc_sum_sq_secondDeriv_eq_sq_laplacian (fun i => by linarith)
    (contDiff_cubeSineSum z R c s) fun i y hy => ?_
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [cube_dirichlet_sine_eq_zero_of_face z hR k.val y i hy, mul_zero]

/-- Continuous functions are square integrable on a cube. -/
theorem memLp_two_cube_of_continuous (z : Vec d) (R : ℝ) {g : Vec d → ℝ} (hg : Continuous g) :
    MemLp g 2 (volumeOn (Q z (R / 2))) := by
  rw [volumeOn_openCube_eq_Icc]
  refine (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr ?_
  exact (hg.pow 2).integrableOn_Icc

/-- The gradient class of a sine mode in the zero-boundary graph is the class of its
classical gradient. -/
theorem h10Gradient_cubeSineGraph (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d) :
    h10Gradient (isOpen_cube z R) (cubeSineGraph z hR k) =
      (cubeSineH10 z hR k).gradMemL2.toHilbertVectorLp := by
  let hU := isOpen_cube z R
  let e := cubeSineH10 z hR k
  let b := toH10HilbertGraph hU e
  let a := cubeSineGraph z hR k
  have hval : h10Value hU (a - b) = 0 := by
    rw [map_sub, show h10Value hU a = cubeSineLp z hR k from h10Value_cubeSineGraph z hR k,
      show h10Value hU b = e.memL2.toLp e.toFun from h10Value_toH10HilbertGraph hU e, sub_eq_zero]
    refine Lp.ext ((cubeSineLp_ae_eq z hR k).trans ?_)
    exact (e.memL2.coeFn_toLp.trans
      (Filter.EventuallyEq.of_eq (cubeSineH10_toFun z hR k))).symm
  obtain ⟨w, hw⟩ := exists_toH10HilbertGraph hU (a - b)
  have ha : ⟪h10Gradient hU a, h10Gradient hU (a - b)⟫_ℝ = 0 := by
    rw [inner_gradient_cubeSineGraph, hval, inner_zero_right, mul_zero]
  have hb : ⟪h10Gradient hU b, h10Gradient hU (a - b)⟫_ℝ = 0 := by
    rw [← hw, show h10Gradient hU b = e.gradMemL2.toHilbertVectorLp from
        h10Gradient_toH10HilbertGraph hU e, h10Gradient_toH10HilbertGraph]
    refine (e.toH1Function.setIntegral_vecDot_grad_eq_inner w.toH1Function).symm.trans ?_
    rw [integral_vecDot_cube_sine_grad z hR k w]
    have hw0 : w.toH1Function.toFun =ᵐ[volumeOn (Q z (R / 2))] 0 := by
      have h := h10Value_toH10HilbertGraph hU w
      rw [hw, hval] at h
      refine w.toH1Function.memL2.coeFn_toLp.symm.trans ?_
      rw [← h]
      exact Lp.coeFn_zero _ _ _
    rw [integral_eq_zero_of_ae, mul_zero]
    filter_upwards [hw0] with x hx
    rw [show w.toFun x = 0 from hx, mul_zero, Pi.zero_apply]
  have h : h10Gradient hU (a - b) = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    nth_rw 1 [map_sub]
    rw [inner_sub_left, ha, hb, sub_zero]
  rw [map_sub, sub_eq_zero] at h
  exact h.trans (h10Gradient_toH10HilbertGraph hU e)

/-- The gradient class of a finite combination of sine graphs is represented by the
classical gradient of the finite sine sum. -/
theorem h10Gradient_sum_cubeSineGraph_ae (z : Vec d) {R : ℝ} (hR : 0 < R)
    (c : CubeSineIndex d → ℝ) (s : Finset (CubeSineIndex d)) :
    ∀ᵐ x ∂volumeOn (Q z (R / 2)),
      (h10Gradient (isOpen_cube z R) (∑ k ∈ s, c k • cubeSineGraph z hR k) x).toVec =
        classicalGradient (cubeSineSum z R c s) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, map_zero]
    filter_upwards [Lp.coeFn_zero (HilbertVec d) 2 (volumeOn (Q z (R / 2)))] with x hx
    rw [hx]
    funext i
    rw [← euclideanCoordDeriv_eq_classicalGradient_apply, coordDeriv_cubeSineSum,
      Finset.sum_empty]
    rfl
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, map_add, map_smul, h10Gradient_cubeSineGraph]
    filter_upwards [ih, Lp.coeFn_add (c k • (cubeSineH10 z hR k).gradMemL2.toHilbertVectorLp)
        (h10Gradient (isOpen_cube z R) (∑ k ∈ s, c k • cubeSineGraph z hR k)),
      Lp.coeFn_smul (c k) (cubeSineH10 z hR k).gradMemL2.toHilbertVectorLp,
      (cubeSineH10 z hR k).gradMemL2.coeFn_toHilbertVectorLp] with x h₁ h₂ h₃ h₄
    funext i
    have h₁' := congrFun h₁ i
    rw [← euclideanCoordDeriv_eq_classicalGradient_apply, coordDeriv_cubeSineSum] at h₁'
    rw [← euclideanCoordDeriv_eq_classicalGradient_apply, coordDeriv_cubeSineSum,
      Finset.sum_insert hk, h₂, Pi.add_apply, h₃, Pi.smul_apply, h₄, ← h₁']
    have hg : (cubeSineH10 z hR k).grad x i =
        euclideanCoordDeriv i (cubeDirichletSine z R k.val) x := by
      rw [cubeSineH10_grad]
      rfl
    rw [← hg]
    rfl

end

end IsotropicDrift.Foundations.NewtonForms
