/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillIsometry
import IsotropicDrift.Foundations.CoarseGrainedPerm.OrthoEquiv
import PDEFoundation.Sobolev.H1.Linear
import PDEFoundation.Sobolev.H1.Affine

/-!
# Sobolev transport under the fill actions

An affine signed permutation transports weak gradients by its linear
part. Both directions are available for the test functions in the
annular Neumann equations.
-/

public section

open Set Filter MeasureTheory PDE
open scoped Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ} {O : Mat d}

private theorem exists_h1_affine_image (e : Vec d ≃L[ℝ] Vec d) (b : Vec d)
    {U : Set (Vec d)} (u : H1Function U) :
    ∃ v : H1Function ((fun x => e x + b) '' U),
      (∀ x, v (e x + b) = u x) ∧
        ∀ x i, v.grad (e x + b) i = vecDot (u.grad x) (e.symm (basisVec i)) := by
  have he : (fun x => e x + b) '' U = translateSet b (e '' U) := by
    ext x
    rw [mem_translateSet_iff_sub_mem]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [add_sub_cancel_right]
      exact mem_image_of_mem _ hy
    · rintro ⟨y, hy, hxy⟩
      refine ⟨y, hy, ?_⟩
      change e y + b = x
      rw [hxy, sub_add_cancel]
  rw [he]
  refine ⟨(u.compLinearEquiv e).translate b, ?_, ?_⟩
  · intro x
    rw [H1Function.translate_toFun, add_sub_cancel_right, H1Function.compLinearEquiv_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  · intro x i
    rw [H1Function.translate_grad, add_sub_cancel_right, H1Function.compLinearEquiv_grad_apply,
      ContinuousLinearEquiv.symm_apply_apply]

/-- The linear signed permutation preserves the native dot product. -/
theorem fillAction_dot (hO : Homogenization.IsSignedPermutationMatrix O) (u v : Vec d) :
    vecDot (matVecMul O u) (matVecMul O v) = vecDot u v := by
  change vecDot (O *ᵥ u) (O *ᵥ v) = _
  rw [← Foundations.vecDot_mulVec_transpose' O, Matrix.mulVec_mulVec,
    show Oᵀ * O = 1 from hO.transpose_mul_self, Matrix.one_mulVec]

/-- The pushed-forward vector field at a moved point is the orthogonal
image of the original field there. -/
theorem fillAction_actVec (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)
    (F : Vec d → Vec d) (x : Vec d) :
    actVec O z F (fillAction hO z x) = matVecMul O (F x) := by
  rw [actVec, ← fillAction_symm_apply hO z, Homeomorph.symm_apply_apply]

/-- Push an H¹ representative forward by the fill action. -/
theorem exists_fillAction_h1 (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)
    {U : Set (Vec d)} (u : H1Function U) :
    ∃ v : H1Function (fillAction hO z '' U),
      (∀ x, v (fillAction hO z x) = u x) ∧
        ∀ x, v.grad (fillAction hO z x) = matVecMul O (u.grad x) := by
  let e := (Foundations.orthoEquiv O (show Oᵀ * O = 1 from hO.transpose_mul_self)).symm
  have h (x : Vec d) : fillAction hO z x = e x + latticePoint z := fillAction_apply hO z x
  have hFun : (fillAction hO z : Vec d → Vec d) = fun x => e x + latticePoint z := funext h
  rw [hFun]
  obtain ⟨v, hv, hg⟩ := exists_h1_affine_image e (latticePoint z) u
  refine ⟨v, hv, fun x => funext fun i => ?_⟩
  refine (hg x i).trans ?_
  change vecDot (u.grad x) (Oᵀ *ᵥ basisVec i) = (O *ᵥ (u.grad x)) i
  rw [Foundations.vecDot_mulVec_transpose', vecDot_basisVec_right]

/-- Pull a test back from the moved domain to the original domain. -/
theorem exists_fillAction_h1_symm (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)
    {U : Set (Vec d)} (v : H1Function (fillAction hO z '' U)) :
    ∃ u : H1Function U,
      (∀ x, u x = v (fillAction hO z x)) ∧
        ∀ x, matVecMul O (u.grad x) = v.grad (fillAction hO z x) := by
  let e := Foundations.orthoEquiv O (show Oᵀ * O = 1 from hO.transpose_mul_self)
  let b := -e (latticePoint z)
  have he (x : Vec d) : e x + b = (fillAction hO z).symm x := by
    rw [fillAction_symm_apply]
    change e x - e (latticePoint z) = e (x - latticePoint z)
    rw [map_sub]
  have hD : ((fun x => e x + b) '' (fillAction hO z '' U)) = U := by
    rw [show (fun x => e x + b) = ⇑(fillAction hO z).symm from funext he]
    exact (fillAction hO z).symm_image_image U
  have hIso (V : Set (Vec d)) (hV : V = U)
      (u : H1Function V) (hu : ∀ x, u (e x + b) = v x)
      (hg : ∀ x i, u.grad (e x + b) i = vecDot (v.grad x) (e.symm (basisVec i))) :
      ∃ u : H1Function U,
        (∀ x, u x = v (fillAction hO z x)) ∧
          ∀ x, matVecMul O (u.grad x) = v.grad (fillAction hO z x) := by
    subst V
    have hh (x : Vec d) : e (fillAction hO z x) + b = x := by
      rw [he, Homeomorph.symm_apply_apply]
    refine ⟨u, ?_, ?_⟩
    · intro x
      have h := hu (fillAction hO z x)
      rwa [hh] at h
    intro x
    have hG : u.grad x = Oᵀ *ᵥ (v.grad (fillAction hO z x)) := by
      funext i
      have h := hg (fillAction hO z x) i
      rw [hh] at h
      refine h.trans ?_
      change vecDot (v.grad (fillAction hO z x)) (O *ᵥ basisVec i) =
        (Oᵀ *ᵥ (v.grad (fillAction hO z x))) i
      have he' := Foundations.vecDot_mulVec_transpose' Oᵀ (v.grad (fillAction hO z x)) (basisVec i)
      rw [Matrix.transpose_transpose, vecDot_basisVec_right] at he'
      exact he'
    change O *ᵥ u.grad x = _
    rw [hG, Matrix.mulVec_mulVec, show O * Oᵀ = 1 from hO.mul_transpose_self, Matrix.one_mulVec]
  obtain ⟨u, hu, hg⟩ := exists_h1_affine_image e b v
  exact hIso _ hD u hu hg

end IsotropicDrift.Construction

end
