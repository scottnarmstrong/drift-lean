/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import PDEFoundation.Sobolev.H1.ZeroExtension
import IsotropicDrift.Foundations.PatchB.Linear

/-!
# An `H¹₀(U)` function that is zero outside `U`

`stage3_h10_of_isW10pIn_zero`: every `W^{1,2}_0(U)` datum has an `H¹₀(U)` representative whose
values and gradient vanish outside `U` (the zero extension to `U` itself).
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- A representative of an `IsW10pIn` datum vanishing outside `U`. -/
theorem stage3_h10_of_isW10pIn_zero {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    {Df : Vec d → Vec d} (h : IsW10pIn 2 U f Df) :
    ∃ w : H10Function U, (∀ x, x ∉ U → w.toFun x = 0 ∧ w.grad x = 0) ∧
      w.toFun =ᵐ[volume.restrict U] f ∧ w.grad =ᵐ[volume.restrict U] Df := by
  obtain ⟨w, hw1, hw2⟩ := IsotropicDrift.Foundations.PatchB.exists_h10_of_isW10pIn h
  refine ⟨w.zeroExtend hU hU subset_rfl, fun x hx => ?_, ?_, ?_⟩
  · have h1 : (w.zeroExtend hU hU subset_rfl).toH1Function.toFun = U.indicator w.toFun := rfl
    have h2 : (w.zeroExtend hU hU subset_rfl).toH1Function.grad = U.indicator w.grad := rfl
    change (w.zeroExtend hU hU subset_rfl).toH1Function.toFun x = 0 ∧
      (w.zeroExtend hU hU subset_rfl).toH1Function.grad x = 0
    rw [h1, h2, indicator_of_notMem hx, indicator_of_notMem hx]
    exact ⟨rfl, rfl⟩
  · have h1 : (w.zeroExtend hU hU subset_rfl).toH1Function.toFun = U.indicator w.toFun := rfl
    change (w.zeroExtend hU hU subset_rfl).toH1Function.toFun =ᵐ[volume.restrict U] f
    rw [h1]
    filter_upwards [hw1, ae_restrict_mem hU.measurableSet] with x hx hxU
    rw [indicator_of_mem hxU]; exact hx
  · have h1 : (w.zeroExtend hU hU subset_rfl).toH1Function.grad = U.indicator w.grad := rfl
    change (w.zeroExtend hU hU subset_rfl).toH1Function.grad =ᵐ[volume.restrict U] Df
    rw [h1]
    filter_upwards [hw2, ae_restrict_mem hU.measurableSet] with x hx hxU
    rw [indicator_of_mem hxU]; exact hx

end IsotropicDrift.UpdateStage3
