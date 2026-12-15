/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.H1.Algebra
public import Mathlib.MeasureTheory.Function.L2Space
import PDEFoundation.Geometry.AxisBox
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.Inequalities.ZeroBoundaryPoincare
import PDEFoundation.Sobolev.Ch4.H10Algebra
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Linear operations and the Poincaré inequality on `H¹₀(U)`

Zero, scalar multiples and sums of `H¹₀(U)` representatives, and the Poincaré inequality
on an arbitrary bounded open set (no convexity or connectedness), obtained by extending by
zero to a coordinate box.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)}

/-- Squared `L²` norm of a representative. -/
theorem norm_toLp_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The zero element of `H¹₀(U)`. -/
theorem exists_h10_zero (hU : IsOpen U) :
    ∃ φ : PDE.H10Function U, φ.toH1Function.grad = fun _ => 0 := by
  refine ⟨PDE.H10Function.ofContDiff hU (f := fun _ => (0 : ℝ)) contDiff_const
    HasCompactSupport.zero ?_, ?_⟩
  · rw [show (fun _ : PDE.Vec d => (0 : ℝ)) = 0 from rfl, tsupport_zero]
    exact Set.empty_subset _
  · rw [PDE.H10Function.ofContDiff_grad]
    funext x i
    simp

/-- A scalar multiple of an `H¹₀(U)` function. -/
theorem exists_h10_smul (a : ℝ) (u : PDE.H10Function U) :
    ∃ φ : PDE.H10Function U, φ.toH1Function = a • u.toH1Function := by
  refine ⟨{
    toH1Function := a • u.toH1Function
    approx := fun n x => a * u.approx n x
    approx_smooth := fun n => contDiff_const.mul (u.approx_smooth n)
    approx_hasCompactSupport := fun n => (u.approx_hasCompactSupport n).mul_left
    approx_support_subset := fun n =>
      (closure_mono (Function.support_mul_subset_right _ _)).trans (u.approx_support_subset n)
    tendsto_approx := ?_
    tendsto_approx_grad := fun i => ?_ }, rfl⟩
  · have h := ENNReal.Tendsto.const_mul (a := ‖a‖ₑ) u.tendsto_approx (Or.inr enorm_ne_top)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [← eLpNorm_const_smul]
    refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_sub]
  · have h := ENNReal.Tendsto.const_mul (a := ‖a‖ₑ) (u.tendsto_approx_grad i)
      (Or.inr enorm_ne_top)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [← eLpNorm_const_smul]
    refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
    have hdiff : DifferentiableAt ℝ (u.approx n) x :=
      (u.approx_smooth n).differentiable (by simp) x
    simp [fderiv_const_mul hdiff, mul_sub]

/-- A difference of `H¹₀(U)` functions. -/
theorem exists_h10_sub (u v : PDE.H10Function U) :
    ∃ φ : PDE.H10Function U, φ.toH1Function = u.toH1Function - v.toH1Function :=
  ⟨PDE.Ch4Infra.h10Sub u v, PDE.Ch4Infra.h10Sub_toH1Function u v⟩

/-- A sum of `H¹₀(U)` functions. -/
theorem exists_h10_add (u v : PDE.H10Function U) :
    ∃ φ : PDE.H10Function U,
      φ.toH1Function.grad = fun x => u.toH1Function.grad x + v.toH1Function.grad x := by
  obtain ⟨w, hw⟩ := exists_h10_smul (-1) v
  obtain ⟨φ, hφ⟩ := exists_h10_sub u w
  refine ⟨φ, ?_⟩
  rw [hφ, PDE.H1Function.sub_grad, hw, PDE.H1Function.smul_grad]
  funext x
  simp

/-- The Poincaré inequality on `H¹₀(U)` for a bounded open set, in one coordinate
direction. -/
theorem exists_poincare_h10 (hU : IsOpen U) (hUb : Bornology.IsBounded U) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : PDE.H10Function U,
      ∫ x in U, φ.toH1Function.toFun x ^ 2 ≤
        C ^ 2 * ∫ x in U, φ.toH1Function.grad x i ^ 2 := by
  obtain ⟨R, hR, hsub⟩ := hUb.subset_ball_lt 0 0
  set a : PDE.Vec d := fun _ => -R with ha
  set b : PDE.Vec d := fun _ => R with hb
  have hV : IsOpen (PDE.axisBox a b) := PDE.isOpen_axisBox a b
  have hUV : U ⊆ PDE.axisBox a b := by
    intro x hx j _
    have h := hsub hx
    rw [Metric.mem_ball, dist_zero_right] at h
    have hj := (norm_le_pi_norm x j).trans_lt h
    rw [Real.norm_eq_abs, abs_lt] at hj
    exact hj
  have hab : ∀ j, a j < b j := fun j => by
    simp only [ha, hb]; linarith only [hR]
  refine ⟨2 * R, by positivity, fun φ => ?_⟩
  have h := PDE.h10_setIntegral_sq_le_side_sq_setIntegral_sq_grad_coord_on_axisBox
    (φ.zeroExtend hV hU hUV) hab i
  have hside : b i - a i = 2 * R := by simp only [ha, hb]; ring
  have hres : (volume.restrict (PDE.axisBox a b)).restrict U = volume.restrict U :=
    Measure.restrict_restrict_of_subset hUV
  have h1 : ∫ x in PDE.axisBox a b, (φ.zeroExtend hV hU hUV).toH1Function.toFun x ^ 2 =
      ∫ x in U, φ.toH1Function.toFun x ^ 2 := by
    rw [← hres, ← integral_indicator hU.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ U <;> simp [hx]
  have h2 : ∫ x in PDE.axisBox a b, (φ.zeroExtend hV hU hUV).toH1Function.grad x i ^ 2 =
      ∫ x in U, φ.toH1Function.grad x i ^ 2 := by
    rw [← hres, ← integral_indicator hU.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ U <;> simp [hx]
  rw [hside] at h
  rwa [← h1, ← h2]

end IsotropicDrift.Foundations
