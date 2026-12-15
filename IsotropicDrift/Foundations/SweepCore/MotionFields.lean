/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.MotionGeometry
import PDEFoundation.Analysis.Newtonian.Matrix.ChangeLinear

/-!
# Scalar, vector, and matrix transport in sweep coordinates

These are the entry formulas and changes of variables for the action
of Section 8, used in the covariance part of Section 8.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d : ℕ} {O : Mat d} (hO : Homogenization.IsSignedPermutationMatrix O)
variable (z : Fin d → ℤ)

local notation "T" => sweepMotion hO z

/-- Scalar values are unchanged at the corresponding point. -/
theorem actScalar_sweepMotion (g : Vec d → ℝ) (x : Vec d) :
    actScalar O z g (T x) = g x := by
  unfold actScalar
  rw [← sweepMotion_symm_apply hO z, Homeomorph.symm_apply_apply]

/-- At each permuted coordinate the signed matrix acts by a scalar. -/
theorem matVecMul_signed_apply {σ : Equiv.Perm (Fin d)} {s : Fin d → ℝ}
    (h : ∀ i j, O i j = if i = σ j then s j else 0) (v : Vec d) (i : Fin d) :
    matVecMul O v (σ i) = s i * v i := by
  unfold matVecMul
  rw [Finset.sum_eq_single i]
  · rw [h, ite_eq_left rfl]
  · intro j _ hj
    rw [h, ite_eq_right (fun he => hj ((σ.injective he).symm)), zero_mul]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

/-- At the permuted pair of matrix coordinates, conjugation acts by
the product of the corresponding signs. -/
theorem conjugate_signed_apply {σ : Equiv.Perm (Fin d)} {s : Fin d → ℝ}
    (h : ∀ i j, O i j = if i = σ j then s j else 0) (M : Mat d) (i j : Fin d) :
    (O * M * O.transpose) (σ i) (σ j) = (s i * s j) * M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.transpose_apply, h, ite_eq_left rfl]
    have he : (O * M) (σ i) j = s i * M i j := matVecMul_signed_apply h (fun u => M u j) i
    rw [he]
    ring
  · intro k _ hkj
    rw [Matrix.transpose_apply, h, ite_eq_right (fun he => hkj ((σ.injective he).symm)), mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ _)).elim

/-- The measure transport for an arbitrary set under the sweep motion. -/
theorem measure_sweepMotion_image (U : Set (Vec d)) : volume (T '' U) = volume U := by
  conv_lhs => rw [← (measurePreserving_sweepMotion hO z).map_eq]
  rw [(T).measurableEmbedding.map_apply, Set.preimage_image_eq _ (T).injective]

/-- Change variables in an integral on a moved set. -/
theorem integral_sweepMotion_image (U : Set (Vec d)) (f : Vec d → ℝ) :
    (∫ x in T '' U, f x) = ∫ y in U, f (T y) :=
  (measurePreserving_sweepMotion hO z).setIntegral_image_emb (T).measurableEmbedding _ _

/-- The corresponding restricted almost-everywhere predicates. -/
theorem ae_sweepMotion_iff (U : Set (Vec d)) (P : Vec d → Prop) :
    (∀ᵐ x ∂volumeOn (T '' U), P x) ↔ ∀ᵐ y ∂volumeOn U, P (T y) := by
  have h := (measurePreserving_sweepMotion hO z).restrict_image_emb (T).measurableEmbedding U
  change (∀ᵐ x ∂volume.restrict (T '' U), P x) ↔ ∀ᵐ y ∂volume.restrict U, P (T y)
  rw [← h.map_eq]
  exact (T).measurableEmbedding.ae_map_iff

include hO in
/-- Almost-everywhere vector equality is preserved by the same motion. -/
theorem actVec_congr_ae {F G : Vec d → Vec d} (h : F =ᵐ[volume] G) :
    actVec O z F =ᵐ[volume] actVec O z G := by
  have hU : T '' (univ : Set (Vec d)) = univ := by rw [image_univ, range_eq_univ.mpr (T).surjective]
  have h' := (ae_sweepMotion_iff hO z univ (fun x => actVec O z F x = actVec O z G x))
  rw [hU] at h'
  unfold volumeOn at h'
  simp only [Measure.restrict_univ] at h'
  apply h'.mpr
  filter_upwards [h] with x hx
  rw [actVec_sweepMotion hO z, actVec_sweepMotion hO z, hx]

/-- Vector transport commutes with the subtraction of the current. -/
theorem actVec_sub (O : Mat d) (z : Fin d → ℤ) (F G : Vec d → Vec d) :
    actVec O z (F - G) = actVec O z F - actVec O z G := by
  funext x
  unfold actVec
  change O.mulVec (F _ - G _) = _ - _
  exact Matrix.mulVec_sub _ _ _

end IsotropicDrift.Foundations.SweepCore
