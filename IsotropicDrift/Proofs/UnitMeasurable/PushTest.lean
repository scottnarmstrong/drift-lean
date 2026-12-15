/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UnitMeasurable.Affine
public import PDEFoundation.Sobolev.WeakDerivative
import IsotropicDrift.Foundations.Scaling.ZeroTrace

/-!
# Pushing a test function of the unit ball to `B_s(z)` (Section 13)

For `φ̃` a smooth compactly supported function in `B_1(0)` the amplitude-normalized push
`x ↦ s φ̃ (s⁻¹ (x - z))` is a test function in `B_s(z)` whose gradient at `z + s y` is
`∇φ̃ (y)`.
-/

public section

open MeasureTheory Set PDE Filter

namespace IsotropicDrift.Proofs.UnitMeasurable

variable {d : ℕ}

/-- The homeomorphism `x ↦ s⁻¹ (x - z)`, inverse of `affMap z s`. -/
@[expose] noncomputable def affInv (z : Vec d) {s : ℝ} (hs : 0 < s) : Vec d ≃ₜ Vec d :=
  (Homeomorph.subRight z).trans (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne'))

theorem affInv_apply (z : Vec d) {s : ℝ} (hs : 0 < s) (x : Vec d) :
    affInv z hs x = s⁻¹ • (x - z) := rfl

theorem affInv_affMap (z : Vec d) {s : ℝ} (hs : 0 < s) (y : Vec d) :
    affInv z hs (affMap z s y) = y := by
  rw [affInv_apply, affMap, add_sub_cancel_left, inv_smul_smul₀ hs.ne']

theorem affMap_affInv (z : Vec d) {s : ℝ} (hs : 0 < s) (x : Vec d) :
    affMap z s (affInv z hs x) = x := by
  rw [affInv_apply, affMap, smul_inv_smul₀ hs.ne', add_sub_cancel]

/-- The pushed test function. -/
@[expose] noncomputable def pushTest (z : Vec d) {s : ℝ} (hs : 0 < s)
    (φ : WeakTestFunction (eBall (0 : Vec d) 1)) : WeakTestFunction (eBall z s) where
  toFun x := s * φ.toFun (affInv z hs x)
  contDiff := contDiff_const.mul (φ.contDiff.comp
    ((contDiff_id.sub contDiff_const).const_smul s⁻¹))
  hasCompactSupport :=
    HasCompactSupport.mul_left (f := fun _ => s) (φ.hasCompactSupport.comp_homeomorph (affInv z hs))
  tsupport_subset := by
    intro x hx
    have h : tsupport (fun x => s * φ.toFun (affInv z hs x)) ⊆ affInv z hs ⁻¹' tsupport φ.toFun := by
      refine (tsupport_mul_subset_right (f := fun _ => s)
        (g := fun x => φ.toFun (affInv z hs x))).trans ?_
      exact (tsupport_comp_eq_preimage φ.toFun (affInv z hs)).subset
    have h1 := φ.tsupport_subset (h hx)
    have h2 : affMap z s (affInv z hs x) ∈ eBall z s := by
      rw [← mem_preimage, affMap_preimage_eBall z hs]
      exact h1
    rwa [affMap_affInv] at h2

theorem pushTest_apply (z : Vec d) {s : ℝ} (hs : 0 < s)
    (φ : WeakTestFunction (eBall (0 : Vec d) 1)) (x : Vec d) :
    (pushTest z hs φ).toFun x = s * φ.toFun (affInv z hs x) := rfl

theorem partialDeriv_pushTest (z : Vec d) {s : ℝ} (hs : 0 < s)
    (φ : WeakTestFunction (eBall (0 : Vec d) 1)) (i : Fin d) (y : Vec d) :
    (pushTest z hs φ).partialDeriv i (affMap z s y) = φ.partialDeriv i y := by
  unfold WeakTestFunction.partialDeriv
  have hf : (pushTest z hs φ).toFun = fun x => s * φ.toFun (s⁻¹ • (x - z)) := rfl
  rw [hf, Foundations.Scaling.fderiv_affine_approx (φ.contDiff.differentiable (by simp)) z hs]
  rw [affMap, add_sub_cancel_left, inv_smul_smul₀ hs.ne']

end IsotropicDrift.Proofs.UnitMeasurable

end
