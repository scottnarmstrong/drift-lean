/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.SobolevCovariance
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Foundations.CoarseGrainedPerm.OrthoEquiv
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integral and gradient transport under fill actions

The same geometric action is used on the sampling domains and the
native fields, with the adjoint orthogonal action on test directions.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ} {O : Mat d}
variable (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)

/-- The action preserves the measure restricted to any sampling set. -/
theorem fillAction_measurePreservingOn (U : Set (Vec d)) :
    MeasurePreserving (fillAction hO z) (volumeOn U) (volumeOn (fillAction hO z '' U)) :=
  (fillAction_measurePreserving hO z).restrict_image_emb (fillAction hO z).toMeasurableEquiv.measurableEmbedding U

/-- Almost-everywhere claims on a moved set pull back to the original set. -/
theorem fillAction_ae_iff (U : Set (Vec d)) (P : Vec d → Prop) :
    (∀ᵐ x ∂volumeOn (fillAction hO z '' U), P x) ↔
      ∀ᵐ x ∂volumeOn U, P (fillAction hO z x) := by
  rw [← (fillAction_measurePreservingOn hO z U).map_eq]
  exact (fillAction hO z).toMeasurableEquiv.measurableEmbedding.ae_map_iff

/-- Scalar integrability on a moved set follows from integrability on the
original set. -/
theorem fillAction_memLp_scalar {U : Set (Vec d)} {p : ℝ≥0∞} {f : Vec d → ℝ}
    (hf : MemLp f p (volumeOn U)) :
    MemLp (actScalar O z f) p (volumeOn (fillAction hO z '' U)) := by
  let e := fillAction hO z
  have hp := (fillAction_measurePreservingOn hO z U).symm e.toMeasurableEquiv
  have he : actScalar O z f = f ∘ e.symm := by
    funext x
    change f (matVecMul O.transpose (x - latticePoint z)) = f (e.symm x)
    rw [fillAction_symm_apply]
  rw [he]
  exact hf.comp_measurePreserving hp

/-- Coordinatewise integrability is stable under the orthogonal action. -/
theorem fillAction_memLp_field {U : Set (Vec d)} {p : ℝ≥0∞} {Y : Vec d → Vec d}
    (hY : VecMemLp p U Y) :
    VecMemLp p (fillAction hO z '' U) (actVec O z Y) := by
  intro i
  have hi : (fun x => actVec O z Y x i) =
      fun x => ∑ j : Fin d, O i j * actScalar O z (fun y => Y y j) x := rfl
  rw [hi]
  exact memLp_finsetSum _ fun j _ => (fillAction_memLp_scalar hO z (hY j)).const_mul _

/-- The classical derivative transport holds pointwise even where the
derivative is represented by zero. -/
theorem fillAction_classicalGradient (f : Vec d → ℝ) (x : Vec d) :
    classicalGradient (actScalar O z f) (fillAction hO z x) =
      matVecMul O (classicalGradient f x) := by
  let e := Foundations.orthoEquiv O (show Oᵀ * O = 1 from hO.transpose_mul_self)
  have he : actScalar O z f = fun y => (f ∘ e) (y + -latticePoint z) := by
    funext y
    change f (e (y - latticePoint z)) = _
    rw [sub_eq_add_neg]
    rfl
  have hx : fillAction hO z x + -latticePoint z = e.symm x := by
    rw [fillAction_apply]
    change e.symm x + latticePoint z + -latticePoint z = e.symm x
    rw [add_assoc, add_neg_cancel, add_zero]
  funext i
  change (fderiv ℝ (actScalar O z f) (fillAction hO z x)) (basisVec i) = _
  rw [he, fderiv_comp_add_right, e.comp_right_fderiv, hx, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply, fderiv_apply_eq_vecDot_classicalGradient]
  change vecDot (classicalGradient f x) (Oᵀ *ᵥ basisVec i) = (O *ᵥ (classicalGradient f x)) i
  rw [Foundations.vecDot_mulVec_transpose', vecDot_basisVec_right]

end IsotropicDrift.Construction

end
