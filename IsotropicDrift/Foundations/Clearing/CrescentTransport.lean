/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.CrescentCoefficient
public import IsotropicDrift.Foundations.Poincare.CrescentPoincare
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Exact change of coordinates on a crescent

Section 4 of an earlier version, proof step `e.annular.8`.
The straightened shell and the physical crescent have inverse charts.
Lebesgue change of variables and the chain rule retain the domain's
clipped walls.
-/

public section

open Set MeasureTheory Filter PDE
open scoped Topology

namespace IsotropicDrift.Foundations.Clearing

open Poincare

variable {d : ℕ} {q : ℝ}
variable (T : CoordEquiv d) (β : Vec d) (I : Finset (Fin d))

private theorem enclosure_on_unitShell (hq : 1 < q)
    (hsmall : vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2) :
    ∀ x ∈ roundAnnulus (0 : Vec d) 1 q,
      vecNormSq (T.symm (vecEuclideanNorm x • β)) < 1 :=
  fun _ hx => crescent_enclosure_of_small T β hq hsmall (roundAnnulus_subset_paddedClosedShell hq hx)

private theorem ne_zero_of_mem_unitShell (hq : 1 < q) {x : Vec d}
    (hx : x ∈ roundAnnulus (0 : Vec d) 1 q) : x ≠ 0 :=
  vecEuclideanNorm_pos_iff.mp
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (roundAnnulus_subset_paddedClosedShell hq hx).1)

/-- The inverse radial map is a left inverse on the physical crescent. -/
theorem crescentChart_leftInvOn (hq : 1 < q)
    (hsmall : vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2) :
    LeftInvOn (crescentChartInv T β) (crescentChart T β) (physicalCrescent T β I q) :=
  fun x hx => crescentChartInv_chart T β (ne_zero_of_mem_unitShell hq hx.1)
    (enclosure_on_unitShell T β hq hsmall x hx.1)

/-- The forward radial map is a left inverse on the straightened shell. -/
theorem crescentChartInv_leftInvOn (hq : 1 < q)
    (hsmall : vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2) :
    LeftInvOn (crescentChart T β) (crescentChartInv T β) (orthantShell I q) :=
  fun x hx => crescentChart_chartInv T β (ne_zero_of_mem_unitShell hq hx.1)
    (enclosure_on_unitShell T β hq hsmall x hx.1)

/-- The derivative of the inverse chart is the inverse of the derivative
of the forward chart at all open physical crescent points. -/
theorem fderiv_crescentChartInv_comp_crescentChart (hq : 1 < q)
    (hsmall : vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2)
    {x : Vec d} (hx : x ∈ physicalCrescent T β I q) :
    (fderiv ℝ (crescentChartInv T β) (crescentChart T β x)).comp
      (fderiv ℝ (crescentChart T β) x) = ContinuousLinearMap.id ℝ (Vec d) := by
  have hφ₁ := contDiffOn_forward_crescentChart T β hq hsmall I x hx
  have hφ : DifferentiableAt ℝ (crescentChart T β) x :=
    (hφ₁.contDiffAt ((isOpen_physicalCrescent T β I q).mem_nhds hx)).differentiableAt (by norm_num)
  have hMap := mapsTo_crescentChart hq T β I (enclosure_on_unitShell T β hq hsmall)
  have hy := (hMap hx).1
  have hψ₁ := contDiffOn_crescentChartInv T β hq hsmall _ hy
  have hψ : DifferentiableAt ℝ (crescentChartInv T β) (crescentChart T β x) :=
    (hψ₁.contDiffAt ((isOpen_roundAnnulus _ _ _).mem_nhds hy)).differentiableAt (by norm_num)
  have he : crescentChartInv T β ∘ crescentChart T β =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_physicalCrescent T β I q).mem_nhds hx] with y hy
    exact crescentChart_leftInvOn T β I hq hsmall hy
  rw [← (hψ.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv, he.fderiv_eq, fderiv_id]

/-- The inverse Jacobian is the reciprocal of the physical chart Jacobian. -/
theorem abs_det_fderiv_crescentChartInv (hq : 1 < q)
    (hsmall : vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2)
    {y : Vec d} (hy : y ∈ orthantShell I q) :
    |(fderiv ℝ (crescentChartInv T β) y).det| =
      |(fderiv ℝ (crescentChart T β) (crescentChartInv T β y)).det|⁻¹ := by
  have hx := mapsTo_crescentChartInv hq T β I (enclosure_on_unitShell T β hq hsmall) hy
  have he := fderiv_crescentChartInv_comp_crescentChart T β I hq hsmall hx
  rw [crescentChartInv_leftInvOn T β I hq hsmall hy] at he
  have hd := congrArg (fun L : Vec d →L[ℝ] Vec d => L.det) he
  change LinearMap.det (_ ∘ₗ _) = LinearMap.det (LinearMap.id : Vec d →ₗ[ℝ] Vec d) at hd
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  have habs := congrArg abs hd
  rw [abs_mul, abs_one] at habs
  exact eq_inv_of_mul_eq_one_left habs

/-- Change of variables from the actual physical crescent to its exact
orthant shell. -/
theorem integral_on_physicalCrescent_eq (hq : 1 < q)
    (hsmall : vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2) (f : Vec d → ℝ) :
    (∫ x in physicalCrescent T β I q, f x) =
      ∫ y in orthantShell I q,
        |(fderiv ℝ (crescentChart T β) (crescentChartInv T β y)).det|⁻¹ *
          f (crescentChartInv T β y) := by
  let A := orthantShell I q
  let B := physicalCrescent T β I q
  let ψ := crescentChartInv T β
  have hψmap := mapsTo_crescentChartInv hq T β I (enclosure_on_unitShell T β hq hsmall)
  have hφmap := mapsTo_crescentChart hq T β I (enclosure_on_unitShell T β hq hsmall)
  have himg : Set.image ψ A = B := by
    refine Subset.antisymm hψmap.image_subset ?_
    intro x hx
    exact ⟨crescentChart T β x, hφmap hx, crescentChart_leftInvOn T β I hq hsmall hx⟩
  have hD (y : Vec d) (hy : y ∈ A) : HasFDerivWithinAt ψ (fderiv ℝ ψ y) A y :=
    ((contDiffOn_crescentChartInv T β hq hsmall _ hy.1).contDiffAt
      ((isOpen_roundAnnulus _ _ _).mem_nhds hy.1)).differentiableAt
        (by norm_num) |>.hasFDerivAt.hasFDerivWithinAt
  have hInj : InjOn ψ A := (crescentChartInv_leftInvOn T β I hq hsmall).injOn
  change (∫ x in B, f x) = _
  rw [← himg]
  refine (integral_image_eq_integral_abs_det_fderiv_smul volume
    (isOpen_orthantShell I q).measurableSet hD hInj f).trans ?_
  refine setIntegral_congr_fun (isOpen_orthantShell I q).measurableSet fun y hy => ?_
  rw [smul_eq_mul]
  exact congrArg (· * f (ψ y)) (abs_det_fderiv_crescentChartInv T β I hq hsmall hy)

end IsotropicDrift.Foundations.Clearing
