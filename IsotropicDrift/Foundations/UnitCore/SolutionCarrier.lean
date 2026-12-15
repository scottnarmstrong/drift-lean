/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import IsotropicDrift.Foundations.UnitCore.CoefficientExtension
import IsotropicDrift.Foundations.UnitCore.WellPosed
import IsotropicDrift.Foundations.SolutionOperators.Duality
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.Ch4.H10

/-!
# Smooth tests and the unit-trace carrier

The formulation of e.unit in Section 13, gives the same
trace problem with smooth tests or with all zero-trace energy tests.
This identifies the internal carrier with the value and gradient
used by the installation problem.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift

variable {d : ℕ} {W : Set (Vec d)} {a : CoeffField d} {F : Vec d → Vec d}
variable {κ M : ℝ} {u : H1Function W}

/-- The smooth-test formulation of e.unit agrees with its energy-test
formulation on the affine zero-trace space. -/
theorem unit_trace_weak_adjoint_iff_smooth (hd : 3 ≤ d) (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) (ha : IsBoundedCoercive a W κ M) (hF : MemDriftLpOn W F)
    (htrace : MemH10 W (fun x => u x - 1)) :
    IsWeakAdjointSol a F W u ↔
      ∀ φ : WeakTestFunction W,
        IntegrableOn (fun x => vecDot (matVecMul (a x).transpose (u.grad x) + u x • F x)
          (φ.grad x)) W ∧
        ∫ x in W, vecDot (matVecMul (a x).transpose (u.grad x) + u x • F x) (φ.grad x) = 0 := by
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hWb.measure_lt_top.ne
  let w := ofMemH10 hW (u - H1Function.const 1) htrace
  have hw (x : Vec d) : w x = u x - 1 := rfl
  have hgrad : w.grad = u.grad := by
    funext x
    change u.grad x - 0 = u.grad x
    exact sub_zero _
  have hL : MemLp u.toFun (testExponent d) (volumeOn W) := by
    refine MemLp.ae_eq ?_ ((memLp_const (1 : ℝ)).add (memLp_h10_testExponent hd hW hWb w))
    exact Filter.Eventually.of_forall fun x => by
      change 1 + w x = u x
      rw [hw, add_comm, sub_add_cancel]
  let aT : CoeffField d := fun x => (a x).transpose
  let P : Vec d → Vec d := fun x => u x • F x
  have hD : DivergenceFormL2DataOn aT W u 0 P := by
    refine ⟨(isBoundedCoercive_transpose ha).memVectorL2On_matVecMul u.gradMemL2, ?_,
      memVectorL2On_smul_drift hd hF hL⟩
    exact MemLp.zero
  have hFlux (v : Vec d → Vec d) (x : Vec d) :
      vecDot (matVecMul (aT x) (u.grad x) + P x) (v x) =
        vecDot (matVecMul (aT x) (u.grad x)) (v x) + vecDot (P x) (v x) := by
    simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  constructor
  · intro hu φ
    have h := (to_divergence_form hu).toIsWeakDivergenceFormSolutionOn hW φ
    have hi := hD.testable φ
    have hi₁ : IntegrableOn (fun x => vecDot (matVecMul (aT x) (u.grad x)) (φ.grad x)) W :=
      hi.flux_integrable
    have hi₂ : IntegrableOn (fun x => vecDot (P x) (φ.grad x)) W := hi.forcing_integrable
    have hEq : (∫ x in W, vecDot (matVecMul (aT x) (u.grad x)) (φ.grad x)) =
        -(∫ x in W, vecDot (P x) (φ.grad x)) := by
      simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] using h.2
    change IntegrableOn (fun x => vecDot (matVecMul (aT x) (u.grad x) + P x) (φ.grad x)) W ∧
      ∫ x in W, vecDot (matVecMul (aT x) (u.grad x) + P x) (φ.grad x) = 0
    simp_rw [hFlux]
    exact ⟨hi₁.add hi₂, (integral_add hi₁ hi₂).trans (add_eq_zero_iff_eq_neg.mpr hEq)⟩
  · intro hu
    have hsol : IsWeakDivergenceFormL2SolutionOn aT W u 0 P := by
      refine ⟨hD, fun φ => ?_⟩
      have hi := hD.testable φ
      have hi₁ : IntegrableOn (fun x => vecDot (matVecMul (aT x) (u.grad x)) (φ.grad x)) W :=
        hi.flux_integrable
      have hi₂ : IntegrableOn (fun x => vecDot (P x) (φ.grad x)) W := hi.forcing_integrable
      have he : (∫ x in W, vecDot (matVecMul (aT x) (u.grad x) + P x) (φ.grad x)) = 0 := (hu φ).2
      simp_rw [hFlux] at he
      rw [integral_add hi₁ hi₂] at he
      simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] using eq_neg_of_add_eq_zero_left he
    have hH10 := hsol.toH10SolutionOn
    apply SolutionOperators.isWeakAdjointSol_of_unitTrace_flux hd hW hWb ha hF
      ⟨w, Filter.Eventually.of_forall fun x => (hw x).symm, Filter.Eventually.of_forall fun x => by rw [hgrad]⟩
    intro φ
    obtain ⟨hi, he⟩ := hH10 φ
    change (∫ x in W, vecDot (matVecMul (aT x) (u.grad x) + P x) (φ.grad x)) = 0
    rw [show (fun x => vecDot (matVecMul (aT x) (u.grad x) + P x) (φ.grad x)) =
      (fun x => vecDot (matVecMul (aT x) (u.grad x)) (φ.grad x) + vecDot (P x) (φ.grad x)) from
      funext (hFlux φ.grad), integral_add hi.flux_integrable hi.forcing_integrable]
    rw [he]
    simp

end IsotropicDrift.Foundations.UnitCore
