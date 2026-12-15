/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovarianceClose.Basics
import IsotropicDrift.Foundations.CoarseGrainedPerm.OrthoEquiv

/-!
# Vector averages, the Newtonian gradient and the Green gradient under a motion (Section 11)

`∇Γ(O v) = O ∇Γ(v)`, `∇_y G(Ty, Tc; ·) = O ∇_y G`, and the averages over a cube of a vector field
of the form `O F(T⁻¹ ·)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

variable {d : ℕ} (g : UpdCovMotion d)

namespace UpdCovMotion

/-- The linear part as a continuous linear equivalence. -/
@[expose] noncomputable def oequiv : Vec d ≃L[ℝ] Vec d := (Foundations.orthoEquiv g.O g.transpose_mul).symm

theorem oequiv_apply (v : Vec d) : g.oequiv v = matVecMul g.O v := rfl

/-- The vector-valued change of variables on a set. -/
theorem setIntegral_image_vec (U : Set (Vec d)) (F : Vec d → Vec d) :
    (∫ x in g.T '' U, F x) = ∫ y in U, F (g.T y) :=
  (g.measurePreserving.setIntegral_image_emb g.T.measurableEmbedding F U)

theorem setAverage_image_vec (U : Set (Vec d)) (F : Vec d → Vec d) :
    (⨍ x in g.T '' U, F x) = ⨍ y in U, F (g.T y) := by
  rw [setAverage_eq, setAverage_eq, g.setIntegral_image_vec, measureReal_def, measureReal_def,
    g.volume_image]

/-- The average of the rotated field is the rotated average. -/
theorem setAverage_matVecMul (U : Set (Vec d)) (F : Vec d → Vec d) :
    (⨍ y in U, matVecMul g.O (F y)) = matVecMul g.O (⨍ y in U, F y) := by
  have h := g.oequiv.integral_comp_comm F (μ := volume.restrict U)
  simp only [setAverage_eq] at *
  simp only [oequiv_apply] at h
  rw [h]
  simp only [measureReal_def]
  change _ = g.O.mulVec ((volume.real U)⁻¹ • ∫ y in U, F y)
  rw [Matrix.mulVec_smul]
  rfl

/-- `∇Γ(O v) = O ∇Γ(v)` (all `v`, the derivative being the Fréchet derivative). -/
theorem newtonGrad_O (v : Vec d) :
    newtonGrad d (matVecMul g.O v) = matVecMul g.O (newtonGrad d v) := by
  have hcomp : (newtonKernel d) ∘ (g.oequiv : Vec d → Vec d) = newtonKernel d := by
    funext y
    exact g.newtonKernel_O y
  have hf := g.oequiv.comp_right_fderiv (f := newtonKernel d) (x := v)
  rw [hcomp] at hf
  funext k
  obtain ⟨i, rfl⟩ := g.perm.surjective k
  rw [g.coord_O]
  have h : newtonGrad d v i = g.sgn i * newtonGrad d (matVecMul g.O v) (g.perm i) := by
    change fderiv ℝ (newtonKernel d) v (basisVec i) = _
    rw [hf]
    change fderiv ℝ (newtonKernel d) (matVecMul g.O v) (matVecMul g.O (basisVec i)) = _
    rw [g.O_basisVec, map_smul, smul_eq_mul]
    rfl
  rw [h, ← mul_assoc, g.sgn_mul_self, one_mul]

theorem newtonGrad_T_sub (x y : Vec d) :
    newtonGrad d (g.T x - g.T y) = matVecMul g.O (newtonGrad d (x - y)) := by
  rw [g.T_sub, g.newtonGrad_O]

theorem T_sub_eq_zero {c x : Vec d} : g.T x = g.T c ↔ x = c := g.T.injective.eq_iff

theorem T_add_smul (c v : Vec d) (s : ℝ) :
    g.T (c + s • v) = g.T c + s • matVecMul g.O v := by
  rw [g.T_eq_add, g.T_eq_add, g.matVecMul_O_add, g.matVecMul_O_smul]
  abel

/-- The Green gradient of the ball moves with the motion (Section 11). -/
theorem greenGrad_T (c : Vec d) (R : ℝ) (x y : Vec d) :
    greenGrad (g.T c) R (g.T x) (g.T y) = matVecMul g.O (greenGrad c R x y) := by
  classical
  unfold greenGrad
  by_cases hx : x = c
  · subst hx
    simp only [ite_true]
    exact g.newtonGrad_T_sub y x
  · have hx' : g.T x ≠ g.T c := fun h => hx (g.T_sub_eq_zero.mp h)
    simp only [hx, hx', ite_false]
    have hn : vecEuclideanNorm (g.T x - g.T c) = vecEuclideanNorm (x - c) := g.norm_T_sub x c
    rw [hn, g.matVecMul_O_sub, g.matVecMul_O_smul]
    have hstar : g.T c + (R ^ 2 / vecEuclideanNorm (x - c) ^ 2) • (g.T x - g.T c) =
        g.T (c + (R ^ 2 / vecEuclideanNorm (x - c) ^ 2) • (x - c)) := by
      rw [g.T_add_smul, g.T_sub]
    rw [hstar, g.newtonGrad_T_sub y x, g.newtonGrad_T_sub y]

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
