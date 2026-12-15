/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.H1.Pairing

/-!
# The energy identity of a zero-data Dirichlet solution (Section 11)

Testing the weak equation of `IsDirichletSolution B A F 0 0 0 u Du` with the solution itself
(which lies in `H¹₀(B)`): `∫_B (A Du + F)·Du = 0`.
-/

public section

open MeasureTheory PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {B : Set (Vec d)} {A : Vec d → Mat d} {F : Vec d → Vec d}

open Foundations RoughDrift in
/-- A zero-data Dirichlet solution is its own test function:
`∫_B (A Du + F)·Du = 0`, with the integrand integrable on `B`. -/
theorem dirichlet_energy_identity (hB : IsOpen B) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du) :
    IntegrableOn (fun x => vecDot (matVecMul (A x) (Du x) + F x) (Du x)) B ∧
      ∫ x in B, vecDot (matVecMul (A x) (Du x) + F x) (Du x) = 0 := by
  obtain ⟨-, -, -, -, -, -, ⟨W, hW, hWu, hWD⟩, htest⟩ := h
  obtain ⟨w, hw⟩ := H1Function.memH10_of_hasSupportedSmoothApproximation W.toH1Function hW
  have hg := grad_ae_eq_of_ae_eq hB W.toH1Function w.toH1Function
    (Filter.Eventually.of_forall fun x => (congrFun hw x).symm)
  have hD : w.toH1Function.grad =ᵐ[volume.restrict B] Du := by
    filter_upwards [hg, hWD] with x h1 h2
    rw [← h1]
    simpa using h2
  obtain ⟨hi, -, he⟩ := htest w
  have hcongr : (fun x => vecDot (matVecMul (A x) (Du x) + F x) (w.grad x)) =ᵐ[volume.restrict B]
      fun x => vecDot (matVecMul (A x) (Du x) + F x) (Du x) := by
    filter_upwards [hD] with x hx
    rw [← hx]
  refine ⟨hi.congr hcongr, ?_⟩
  rw [← integral_congr_ae hcongr, he]
  simp
