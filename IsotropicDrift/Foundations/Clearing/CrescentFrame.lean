/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.CrescentPoincare
public import IsotropicDrift.Foundations.Neumann.Energy
public import PDEFoundation.Sobolev.H1.Linear

/-! # Transport through the orthonormal frame

In `ss.current.lift#shell-chart` (Section 4 of an earlier version), the coordinates can be
rotated before applying the perturbation estimate. The Euclidean metric,
volume, and full Neumann pairing are invariant under this frame.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Clearing

open Poincare Neumann

variable {d : ℕ}

private theorem vecNormSq_map_of_euclideanNorm (e : CoordEquiv d)
    (he : ∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x) (x : Vec d) :
    vecNormSq (e x) = vecNormSq x := by
  rw [← vecEuclideanNorm_sq, he, vecEuclideanNorm_sq]

/-- A Euclidean linear frame preserves the native scalar product. -/
theorem vecDot_map_of_euclideanNorm (e : CoordEquiv d)
    (he : ∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x) (x y : Vec d) :
    vecDot (e x) (e y) = vecDot x y := by
  have h := vecNormSq_map_of_euclideanNorm e he (x + y)
  rw [map_add, vecNormSq_add_expand, vecNormSq_add_expand,
    vecNormSq_map_of_euclideanNorm e he, vecNormSq_map_of_euclideanNorm e he] at h
  linarith only [h]

/-- The inverse of a Euclidean frame preserves the same norm. -/
theorem vecEuclideanNorm_symm_eq_of_euclideanNorm (e : CoordEquiv d)
    (he : ∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x) (x : Vec d) :
    vecEuclideanNorm (e.symm x) = vecEuclideanNorm x := by
  simpa only [e.apply_symm_apply] using (he (e.symm x)).symm

private theorem jacobian_eq_one_of_euclideanNorm (e : CoordEquiv d)
    (he : ∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x) :
    |(LinearMap.det e.toLinearMap)⁻¹| = 1 := by
  let B := euclideanBall (0 : Vec d) 1
  have hB : Set.image e B = B := by
    have hmem (x : Vec d) : e x ∈ B ↔ x ∈ B := by
      simp only [B, mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : 0 < (1 : ℝ)),
        sub_zero, he]
    exact Subset.antisymm (image_subset_iff.mpr fun x hx => (hmem x).mpr hx)
      (fun y hy => ⟨e.symm y, (hmem (e.symm y)).mp (by
        simpa only [e.apply_symm_apply] using hy), e.apply_symm_apply y⟩)
  have h := setIntegral_comp_linearEquiv e B (fun _ => (1 : ℝ))
  rw [hB] at h
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  have hV : 0 < volume.real B :=
    ENNReal.toReal_pos (volume_euclideanBall_pos _ (by norm_num)).ne'
      (volume_euclideanBall_ne_top _ (by norm_num))
  exact mul_right_cancel₀ hV.ne' (h.symm.trans (one_mul _).symm)

/-- Restricted volume is carried exactly to the image by a Euclidean
linear frame. -/
theorem measurePreserving_volumeOn_of_euclideanNorm (e : CoordEquiv d)
    (he : ∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x) (U : Set (Vec d)) :
    MeasurePreserving e (volumeOn U) (volumeOn (Set.image e U)) :=
  ⟨e.continuous.measurable, by
    rw [map_linearEquiv_volumeOn, jacobian_eq_one_of_euclideanNorm e he,
      ENNReal.ofReal_one, one_smul]⟩

private theorem integralIn_comp_of_euclideanNorm (e : CoordEquiv d)
    (he : ∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x)
    (U : Set (Vec d)) (f : Vec d → ℝ) :
    (∫ x in U, f (e x)) = ∫ y in Set.image e U, f y := by
  rw [setIntegral_comp_linearEquiv, jacobian_eq_one_of_euclideanNorm e he, one_smul]

/-- Under a Euclidean frame the transformed weak gradient is the old
gradient carried forward by the frame. -/
theorem compLinearEquiv_grad_of_euclideanNorm (e : CoordEquiv d)
    (he : ∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x)
    {U : Set (Vec d)} (v : H1Function U) (x : Vec d) :
    (v.compLinearEquiv e).grad x = e (v.grad (e.symm x)) := by
  funext i
  rw [H1Function.compLinearEquiv_grad_apply,
    ← vecDot_map_of_euclideanNorm e he, e.apply_symm_apply,
    vecDot_basisVec_right]

private theorem exists_h1_image_of_euclideanNorm (e : CoordEquiv d)
    (he : ∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x)
    {U V : Set (Vec d)} (hV : Set.image e U = V) (u : H1Function U) :
    ∃ v : H1Function V,
      (∀ x, v x = u (e.symm x)) ∧ (∀ x, v.grad x = e (u.grad (e.symm x))) := by
  subst V
  exact ⟨u.compLinearEquiv e, u.compLinearEquiv_apply e,
    compLinearEquiv_grad_of_euclideanNorm e he u⟩

/-- Scalar Neumann solutions on the physical crescent transport through
the Euclidean chart frame with the equation against every energy test. -/
theorem isWeakSolution_compLinearEquiv_of_euclideanNorm (e : CoordEquiv d)
    (he : ∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x)
    {U : Set (Vec d)} {u : H1Function U} {f : Vec d → ℝ}
    (hu : IsWeakSolution u f 0) :
    IsWeakSolution (u.compLinearEquiv e) (fun y => f (e.symm y)) 0 := by
  refine ⟨H1Function.memL2On_comp_symm e hu.1, fun _ => MemLp.zero, ?_⟩
  intro v
  have hU : Set.image e.symm (Set.image e U) = U := by
    rw [Set.image_image]
    exact Set.image_congr (fun x _ => e.symm_apply_apply x) |>.trans (Set.image_id U)
  obtain ⟨w, hw, hgw⟩ := exists_h1_image_of_euclideanNorm e.symm
    (vecEuclideanNorm_symm_eq_of_euclideanNorm e he) hU v
  have hD : (∫ x in U, vecDot (u.grad x) (w.grad x)) =
      ∫ y in Set.image e U, vecDot ((u.compLinearEquiv e).grad y) (v.grad y) := by
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans
      (integralIn_comp_of_euclideanNorm e he U _)
    rw [hgw, e.symm_symm, compLinearEquiv_grad_of_euclideanNorm e he,
      e.symm_apply_apply, ← vecDot_map_of_euclideanNorm e he, e.apply_symm_apply]
  have hF : (∫ x in U, f x * w x) =
      ∫ y in Set.image e U, f (e.symm y) * v y := by
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans
      (integralIn_comp_of_euclideanNorm e he U _)
    rw [hw, e.symm_symm, e.symm_apply_apply]
  calc
    _ = ∫ x in U, vecDot (u.grad x) (w.grad x) := hD.symm
    _ = ∫ x in U, f x * w x := by
      simpa only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero, add_zero]
        using hu.2.2 w
    _ = _ := by
      simpa only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero, add_zero]
        using hF

/-- A Euclidean change of source frame keeps the physical wall parameters
and composes the row map with the inverse frame. -/
theorem image_scaledPhysicalCrescent_of_euclideanNorm (e T : CoordEquiv d)
    (he : ∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x)
    (β z : Vec d) (R q : ℝ) (I : Finset (Fin d)) :
    Set.image e (scaledPhysicalCrescent z R T β I q) =
      scaledPhysicalCrescent (e z) R (e.symm.trans T) β I q := by
  have hmem (x : Vec d) :
      e x ∈ physicalCrescent (e.symm.trans T) β I q ↔ x ∈ physicalCrescent T β I q := by
    simp only [physicalCrescent, roundAnnulus, euclideanBall, euclideanClosedBall,
      euclideanSqDist, mem_sdiff, mem_inter_iff, mem_ofPred_eq,
      ContinuousLinearEquiv.trans_apply, sub_zero, vecNormSq_map_of_euclideanNorm e he,
      e.symm_apply_apply]
  have hscale (x : Vec d) :
      e x ∈ scaledPhysicalCrescent (e z) R (e.symm.trans T) β I q ↔
        x ∈ scaledPhysicalCrescent z R T β I q := by
    simp only [scaledPhysicalCrescent, mem_translateSet_iff_sub_mem, ← map_sub, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨e.symm y, (hmem (e.symm y)).mp (by simpa only [e.apply_symm_apply] using hy), ?_⟩
      exact e.injective (by rw [map_smul, e.apply_symm_apply, h])
    · rintro ⟨y, hy, h⟩
      exact ⟨e y, (hmem y).mpr hy, by rw [← map_smul, h]⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hscale x).mpr hx
  · intro hy
    exact ⟨e.symm y, (hscale (e.symm y)).mp (by
      simpa only [e.apply_symm_apply] using hy), e.apply_symm_apply y⟩

/-- Rotating the source frame preserves every Euclidean gradient norm. -/
theorem eLpNorm_grad_compLinearEquiv_of_euclideanNorm (e : CoordEquiv d)
    (he : ∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x)
    {U : Set (Vec d)} (u : H1Function U) (p : ℝ≥0∞) :
    eLpNorm (fun y => vecEuclideanNorm ((u.compLinearEquiv e).grad y)) p (volumeOn (Set.image e U)) =
      eLpNorm (fun x => vecEuclideanNorm (u.grad x)) p (volumeOn U) := by
  let g := fun y => vecEuclideanNorm ((u.compLinearEquiv e).grad y)
  have hg : AEStronglyMeasurable g (volumeOn (Set.image e U)) :=
    (u.compLinearEquiv e).gradMemL2.memLp_vecEuclideanNorm.aestronglyMeasurable
  have hnorm := eLpNorm_comp_measurePreserving (p := p) hg
    (measurePreserving_volumeOn_of_euclideanNorm e he U)
  have hcomp : g ∘ e = fun x => vecEuclideanNorm (u.grad x) := by
    funext x
    simp only [g, Function.comp_apply, compLinearEquiv_grad_of_euclideanNorm e he,
      e.symm_apply_apply, he]
  rw [hcomp] at hnorm
  exact hnorm.symm

end IsotropicDrift.Foundations.Clearing
