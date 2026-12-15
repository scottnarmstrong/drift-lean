/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Sobolev
import PDEFoundation.Sobolev.W1p.LinearChangeAffine

/-!
# Pushing `H¹₀` and `W^{1,p}_loc` functions along a motion (`p.records`(v), Section 13)

The pull-back `exists_h10_pull` of the covariance of the update has the push-forward as a
corollary; local `W^{1,p}` membership of a function is transported by the affine push of
`PDEFoundation`.
-/

@[expose] public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

namespace UpdCovMotion

variable {d : ℕ} (g : UpdCovMotion d)

/-- Push an `H¹₀` function forward along the motion. -/
theorem exists_h10_push {U : Set (Vec d)} (v : H10Function U) :
    ∃ ψ : H10Function (g.T '' U), (∀ y, ψ.toH1Function.toFun (g.T y) = v.toH1Function.toFun y) ∧
      ∀ y, ψ.toH1Function.grad (g.T y) = matVecMul g.O (v.toH1Function.grad y) := by
  have key : ∀ V : Set (Vec d), V = g.inv.T '' (g.T '' U) → ∀ v : H10Function V,
      ∃ ψ : H10Function (g.T '' U), (∀ y, ψ.toH1Function.toFun y = v.toH1Function.toFun (g.inv.T y)) ∧
        ∀ y, v.toH1Function.grad (g.inv.T y) = matVecMul g.O.transpose (ψ.toH1Function.grad y) := by
    rintro V rfl v
    exact g.inv.exists_h10_pull (U := g.T '' U) v
  obtain ⟨ψ, h1, h2⟩ := key U (g.inv_image_image U).symm v
  refine ⟨ψ, fun y => ?_, fun y => ?_⟩
  · rw [h1, g.inv_T_T]
  · have h := h2 (g.T y)
    rw [g.inv_T_T] at h
    rw [h]
    change _ = g.O.mulVec (g.O.transpose.mulVec _)
    rw [Matrix.mulVec_mulVec, g.mul_transpose, Matrix.one_mulVec]

/-- The continuous linear equivalence `x ↦ O x`. -/
noncomputable def linEquiv : Vec d ≃L[ℝ] Vec d :=
  (Foundations.orthoEquiv g.O g.transpose_mul).symm

theorem linEquiv_apply (x : Vec d) : g.linEquiv x = matVecMul g.O x := rfl

theorem linEquiv_symm_apply (x : Vec d) : g.linEquiv.symm x = matVecMul g.O.transpose x := rfl

theorem T_eq_linEquiv : (fun x => g.linEquiv x + latticePoint g.z) = g.T := by
  funext x
  rw [g.T_eq_add]
  rfl

/-- Local `W^{1,p}` membership is transported by the motion. -/
theorem w1pLoc_move {U : Set (Vec d)} {p : ℝ≥0∞} (hp : 1 ≤ p) {u u' : Vec d → ℝ}
    (hu : ∀ y, u' (g.T y) = u y) (h : W1pLoc U p u) : W1pLoc (g.T '' U) p u' := by
  intro V' hV' hcomp hsub
  let V : Set (Vec d) := g.T.symm '' V'
  have hVT : g.T '' V = V' := g.T.toEquiv.image_symm_image V'
  have hVo : IsOpen V := g.T.symm.isOpenMap V' hV'
  have hVc : closure V = g.T.symm '' closure V' := (g.T.symm.image_closure V').symm
  have hVcomp : IsCompact (closure V) := by
    rw [hVc]
    exact hcomp.image g.T.symm.continuous
  have hVsub : closure V ⊆ U := by
    rw [hVc]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hsub hx
    rwa [g.T.symm_apply_apply]
  obtain ⟨v, hv⟩ := h V hVo hVcomp hVsub
  let w := v.affinePush hp g.linEquiv (latticePoint g.z)
  have hdom : (fun x => g.linEquiv x + latticePoint g.z) '' V = V' := by
    rw [g.T_eq_linEquiv]
    exact hVT
  refine ⟨w.congrSet hdom, ?_⟩
  rw [W1pFunction.congrSet_toFun]
  have hae : ∀ᵐ y ∂volume.restrict V, v.toFun y = u y := hv
  rw [← hVT] at hV' ⊢
  refine (g.ae_restrict_iff V _).mpr ?_
  filter_upwards [hae] with y hy
  rw [hu, ← hy]
  rw [W1pFunction.affinePush_toFun, g.T_eq_add, add_sub_cancel_right, linEquiv_symm_apply]
  change v.toFun (g.O.transpose.mulVec (g.O.mulVec y)) = _
  rw [Matrix.mulVec_mulVec, g.transpose_mul, Matrix.one_mulVec]

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
