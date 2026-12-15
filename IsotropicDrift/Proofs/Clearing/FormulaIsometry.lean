/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.AnnularLinearity
public import IsotropicDrift.Foundations.Clearing.RemovalTuple
public import PDEFoundation.Sobolev.ClassicalGradient
import PDEFoundation.Sobolev.H1.Linear
import PDEFoundation.Sobolev.H1.Affine
import PDEFoundation.Ambient.Basis

/-! # Transport of the crescent equations under a rigid motion

Each crescent problem is solved uniquely on the physical domain, so the
current of Section 8 is covariant under translations and orthogonal maps
(Section 8). -/

public section

open PDE Set MeasureTheory IsotropicDrift.Foundations
open IsotropicDrift.Foundations.Clearing IsotropicDrift.Foundations.Poincare

namespace IsotropicDrift.Construction

variable {d k : ℕ} {ι : Type*} [Fintype ι]

/-- A rigid motion `y ↦ e y + z` with orthogonal linear part, which preserves
the volume. -/
structure ClearingMotion (d : ℕ) where
  /-- The point map. -/
  point : Vec d ≃ₜ Vec d
  /-- The orthogonal linear part. -/
  lin : Vec d ≃L[ℝ] Vec d
  /-- The translation. -/
  shift : Vec d
  point_apply : ∀ y, point y = lin y + shift
  dot_lin : ∀ a b, vecDot (lin a) (lin b) = vecDot a b
  volume_point : MeasurePreserving point volume volume

namespace ClearingMotion

variable (T : ClearingMotion d)

theorem symm_apply (y : Vec d) : T.point.symm y = T.lin.symm (y - T.shift) := by
  apply T.point.injective
  rw [T.point.apply_symm_apply, T.point_apply, T.lin.apply_symm_apply, sub_add_cancel]

/-- The inverse motion. -/
def symm : ClearingMotion d where
  point := T.point.symm
  lin := T.lin.symm
  shift := -T.lin.symm T.shift
  point_apply y := by rw [T.symm_apply, map_sub, sub_eq_add_neg]
  dot_lin a b := by
    have h := T.dot_lin (T.lin.symm a) (T.lin.symm b)
    rw [T.lin.apply_symm_apply, T.lin.apply_symm_apply] at h
    exact h.symm
  volume_point := T.volume_point.symm T.point.toMeasurableEquiv

theorem dot_lin_left (a b : Vec d) : vecDot (T.lin a) b = vecDot a (T.lin.symm b) := by
  have h := T.dot_lin a (T.lin.symm b)
  rwa [T.lin.apply_symm_apply] at h

theorem norm_lin (a : Vec d) : vecEuclideanNorm (T.lin a) = vecEuclideanNorm a := by
  unfold vecEuclideanNorm vecNormSq
  rw [T.dot_lin]

theorem norm_point_sub (a b : Vec d) :
    vecEuclideanNorm (T.point a - T.point b) = vecEuclideanNorm (a - b) := by
  rw [T.point_apply, T.point_apply, add_sub_add_right_eq_sub, ← map_sub, T.norm_lin]

theorem measurePreserving_restrict_image (U : Set (Vec d)) :
    MeasurePreserving T.point (volume.restrict U) (volume.restrict (T.point '' U)) := by
  have h := T.volume_point.restrict_image_emb T.point.measurableEmbedding U
  exact h

theorem measurePreserving_symm_restrict_image (U : Set (Vec d)) :
    MeasurePreserving T.point.symm (volume.restrict (T.point '' U)) (volume.restrict U) :=
  (T.measurePreserving_restrict_image U).symm T.point.toMeasurableEquiv

theorem setIntegral_image (U : Set (Vec d)) (g : Vec d → ℝ) :
    ∫ y in T.point '' U, g y = ∫ x in U, g (T.point x) :=
  T.volume_point.setIntegral_image_emb T.point.measurableEmbedding g U

/-- The push-forward of an energy function along a rigid motion. -/
theorem exists_pushforward {U V : Set (Vec d)} (hV : V = T.point '' U) (u : H1Function U) :
    ∃ w : H1Function V, (∀ y, w y = u (T.point.symm y)) ∧
      ∀ y, w.grad y = T.lin (u.grad (T.point.symm y)) := by
  have hset : V = translateSet T.shift (T.lin '' U) := by
    rw [hV]
    ext y
    rw [mem_translateSet_iff_sub_mem]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [T.point_apply, add_sub_cancel_right]⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, by rw [T.point_apply, h, sub_add_cancel]⟩
  subst hset
  refine ⟨(u.compLinearEquiv T.lin).translate T.shift, fun y => ?_, fun y => ?_⟩
  · rw [H1Function.translate_toFun, T.symm_apply]
    rfl
  · rw [H1Function.translate_grad, T.symm_apply]
    funext i
    rw [H1Function.compLinearEquiv_grad_apply, ← T.dot_lin_left, vecDot_basisVec_right]

/-- The weak Neumann equation is invariant under rigid motions. -/
theorem isWeakSolution_pushforward {U V : Set (Vec d)} (hV : V = T.point '' U)
    {u : H1Function U} {f : Vec d → ℝ} (hu : Neumann.IsWeakSolution u f 0)
    {w : H1Function V} (hw : ∀ y, w.grad y = T.lin (u.grad (T.point.symm y))) :
    Neumann.IsWeakSolution w (fun y => f (T.point.symm y)) 0 := by
  have hU : U = T.symm.point '' V := by
    change U = T.point.symm '' V
    rw [hV]
    exact (T.point.toEquiv.symm_image_image U).symm
  refine ⟨?_, ?_, fun v => ?_⟩
  · subst hV
    exact hu.1.comp_measurePreserving (T.measurePreserving_symm_restrict_image U)
  · intro i
    exact MemLp.zero
  · obtain ⟨v', hv', hvg⟩ := T.symm.exists_pushforward hU v
    have h := hu.2.2 v'
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero,
      add_zero]
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero,
      add_zero] at h
    change (∫ y in V, vecDot (w.grad y) (v.grad y)) =
      ∫ y in V, f (T.point.symm y) * v y
    change (∫ x in U, vecDot (u.grad x) (v'.grad x)) = ∫ x in U, f x * v' x at h
    have hback (x : Vec d) : T.symm.point.symm x = T.point x := rfl
    have hgrad (x : Vec d) : vecDot (w.grad (T.point x)) (v.grad (T.point x)) =
        vecDot (u.grad x) (v'.grad x) := by
      rw [hw, T.point.symm_apply_apply, hvg, hback]
      exact T.dot_lin_left _ _
    have hval (x : Vec d) : f (T.point.symm (T.point x)) * v (T.point x) = f x * v' x := by
      rw [T.point.symm_apply_apply, hv', hback]
    subst hV
    rw [T.setIntegral_image, T.setIntegral_image]
    simpa only [hgrad, hval] using h

/-- The gradient of a differentiable cutoff transforms as a vector field. -/
theorem classicalGradient_comp_symm {ζ : Vec d → ℝ} (hζ : Differentiable ℝ ζ) (y : Vec d) :
    classicalGradient (fun z => ζ (T.point.symm z)) y =
      T.lin (classicalGradient ζ (T.point.symm y)) := by
  have he : (fun z => ζ (T.point.symm z)) = fun z => ζ (T.lin.symm (z - T.shift)) := by
    funext z
    rw [T.symm_apply]
  have hinner : HasFDerivAt (fun z : Vec d => T.lin.symm (z - T.shift))
      (T.lin.symm : Vec d →L[ℝ] Vec d) y := by
    have h := (T.lin.symm : Vec d →L[ℝ] Vec d).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const T.shift)
    exact h
  have h := (hζ (T.lin.symm (y - T.shift))).hasFDerivAt.comp y hinner
  funext i
  rw [classicalGradient_apply, he, show (fun z => ζ (T.lin.symm (z - T.shift))) =
      ζ ∘ (fun z : Vec d => T.lin.symm (z - T.shift)) from rfl, h.fderiv,
    ContinuousLinearMap.comp_apply, fderiv_apply_eq_vecDot_classicalGradient, T.symm_apply]
  change vecDot _ (T.lin.symm (basisVec i)) = _
  rw [← T.dot_lin_left, vecDot_basisVec_right]

/-- The transported scalar field. -/
@[expose] def scalar (f : Vec d → ℝ) : Vec d → ℝ := fun y => f (T.point.symm y)

/-- The transported vector field. -/
@[expose] def vector (G : Vec d → Vec d) : Vec d → Vec d := fun y => T.lin (G (T.point.symm y))

theorem cutoffSource_push {ζ : Vec d → ℝ} (hζ : Differentiable ℝ ζ) (f : Vec d → ℝ)
    (J : Vec d → Vec d) :
    cutoffSource (T.scalar ζ) (T.scalar f) (T.vector J) = T.scalar (cutoffSource ζ f J) := by
  funext y
  unfold cutoffSource scalar vector
  rw [T.classicalGradient_comp_symm hζ, T.dot_lin]

theorem incomingCurrent_push (date : ι → ℕ) (ζ : ι → Vec d → ℝ) (G : Vec d → Vec d)
    (h : ι → Vec d → Vec d) (j m : ℕ) :
    incomingCurrent date (fun i => T.scalar (ζ i)) (T.vector G) (fun i => T.vector (h i)) j m =
      T.vector (incomingCurrent date ζ G h j m) := by
  funext y
  simp only [incomingCurrent, generationCutoff, interveningCutoff, scalar, vector, map_add,
    map_sum, map_smul]

theorem indicator_push {U V : Set (Vec d)} (hV : V = T.point '' U) (F : Vec d → Vec d) :
    V.indicator (T.vector F) = T.vector (U.indicator F) := by
  funext y
  have hmem : y ∈ V ↔ T.point.symm y ∈ U := by
    rw [hV, T.point.image_eq_preimage_symm]
    rfl
  by_cases hy : y ∈ V
  · rw [indicator_of_mem hy]
    unfold vector
    rw [indicator_of_mem (hmem.mp hy)]
  · rw [indicator_of_notMem hy]
    unfold vector
    rw [indicator_of_notMem (mt hmem.mpr hy), map_zero]

/-- The crescent equations are invariant under rigid motions. -/
theorem isRemovalTuple_push {date : ι → Fin k} {W W' : ι → Set (Vec d)}
    (hW : ∀ i, W' i = T.point '' W i) {ζ : ι → Vec d → ℝ} (hζ : ∀ i, Differentiable ℝ (ζ i))
    {f : Vec d → ℝ} {G : Vec d → Vec d} {h : ι → Vec d → Vec d}
    (hh : IsRemovalTuple date W ζ f G h) :
    IsRemovalTuple date W' (fun i => T.scalar (ζ i)) (T.scalar f) (T.vector G)
      (fun i => T.vector (h i)) := by
  intro i
  obtain ⟨u, hu, hs⟩ := hh i
  obtain ⟨w, _, hw⟩ := T.exists_pushforward (hW i) u
  have hwg : w.grad = T.vector u.grad := funext hw
  refine ⟨w, ?_, ?_⟩
  · change T.vector (h i) = (W' i).indicator w.grad
    rw [hwg, T.indicator_push (hW i), hu]
  · rw [T.incomingCurrent_push (fun l => (date l).val), T.cutoffSource_push (hζ i)]
    exact T.isWeakSolution_pushforward (hW i) hs hw

end ClearingMotion

end IsotropicDrift.Construction
