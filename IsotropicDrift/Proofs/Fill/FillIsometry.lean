/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import Homogenization.Probability.RegCoeffField.Endomorphisms
import IsotropicDrift.Foundations.CoarseGrainedPerm.OrthoEquiv

/-!
# Signed-permutation and lattice actions for the fills

The paper's actions are affine homeomorphisms preserving Lebesgue
measure and Euclidean distance on the native vector carrier.
-/

public section

open Set MeasureTheory PDE
open scoped Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ} {O : Mat d}

/-- The affine action used in the fill covariance clauses. -/
noncomputable def fillAction (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ) :
    Vec d ≃ₜ Vec d :=
  (Homogenization.matVecMulHomeomorph O hO).trans (Homeomorph.addRight (latticePoint z))

/-- The homeomorphism realizes the action on points. -/
theorem fillAction_apply (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ) (x : Vec d) :
    fillAction hO z x = actPoint O z x := by
  unfold fillAction
  rw [Homeomorph.trans_apply, Homogenization.matVecMulHomeomorph_apply]
  rfl

/-- The inverse is the pullback appearing in the scalar action. -/
theorem fillAction_symm_apply (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ) (x : Vec d) :
    (fillAction hO z).symm x = matVecMul O.transpose (x - latticePoint z) := by
  apply (fillAction hO z).injective
  rw [Homeomorph.apply_symm_apply, fillAction_apply]
  change x = O *ᵥ (Oᵀ *ᵥ (x - latticePoint z)) + latticePoint z
  rw [Matrix.mulVec_mulVec, show O * Oᵀ = 1 from hO.mul_transpose_self, Matrix.one_mulVec, sub_add_cancel]

/-- The action preserves Lebesgue measure. -/
theorem fillAction_measurePreserving (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ) :
    MeasurePreserving (fillAction hO z) volume volume :=
  (measurePreserving_add_right volume (latticePoint z)).comp
    (Homogenization.measurePreserving_matVecMul O hO)

/-- The linear part preserves the Euclidean vector norm. -/
theorem fillAction_norm (hO : Homogenization.IsSignedPermutationMatrix O) (x : Vec d) :
    vecEuclideanNorm (matVecMul O x) = vecEuclideanNorm x := by
  apply (pow_left_inj₀ (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _)
    (by norm_num : (2 : ℕ) ≠ 0)).mp
  rw [vecEuclideanNorm_sq, vecEuclideanNorm_sq]
  change vecDot (O *ᵥ x) (O *ᵥ x) = vecDot x x
  rw [← Foundations.vecDot_mulVec_transpose' O, Matrix.mulVec_mulVec,
    show Oᵀ * O = 1 from hO.transpose_mul_self, Matrix.one_mulVec]

/-- The point action preserves Euclidean distances. -/
theorem fillAction_distance (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ) (x y : Vec d) :
    vecEuclideanNorm (fillAction hO z x - fillAction hO z y) = vecEuclideanNorm (x - y) := by
  rw [fillAction_apply, fillAction_apply]
  change vecEuclideanNorm (matVecMul O x + latticePoint z - (matVecMul O y + latticePoint z)) = _
  rw [add_sub_add_right_eq_sub]
  rw [show matVecMul O x - matVecMul O y = matVecMul O (x - y) from
    (Matrix.toLin' O).map_sub _ _ |>.symm]
  exact fillAction_norm hO _

/-- Applying the point action to the source point recovers the original
scalar field value under the scalar action. -/
theorem fillAction_actScalar (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)
    (f : Vec d → ℝ) (x : Vec d) : actScalar O z f (fillAction hO z x) = f x := by
  rw [actScalar, ← fillAction_symm_apply hO z, Homeomorph.symm_apply_apply]

/-- Label transport is injective, including the radius and generation marks. -/
theorem fillAction_label_injective (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ) :
    Function.Injective (Label.act O z) := by
  intro b c h
  have hc : b.center = c.center := (fillAction hO z).injective (congrArg Label.center h)
  have hr := congrArg Label.radius h
  have hg := congrArg Label.generation h
  change b.radius = c.radius at hr
  change b.generation = c.generation at hg
  cases b
  cases c
  simp_all

end IsotropicDrift.Construction

end
