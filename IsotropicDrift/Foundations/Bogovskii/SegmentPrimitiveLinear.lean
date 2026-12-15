/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AnnularSegmentScale

/-!
# Linearity on the Euclidean integrable field space

Section 7 of an earlier version. The representative formula
induces a real-linear map of volume classes.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem integrableNativeFieldOn_of_hilbertLp {d : ℕ} {U : Set (Vec d)} (F : HilbertVectorLp U 1) :
    IntegrableNativeFieldOn U (fun x => (F x).toVec) := by
  have hm := Lp.aestronglyMeasurable F
  have hi := (memLp_one_iff_integrable.mp (Lp.memLp F)).norm
  refine ⟨((PDE.Internal.toHilbert : Vec d ≃L[ℝ] HilbertVec d).symm.continuous.comp_aestronglyMeasurable hm).aemeasurable, ?_⟩
  change Integrable _ (volumeOn U)
  simpa only [HilbertVec.norm_eq_vecEuclideanNorm] using hi

/-- On the whole solve set the primitive induces a linear map into
the space of scalar integrable functions modulo almost-everywhere equality. -/
theorem LocalSegmentPrimitive.exists_linearMap {d : ℕ} (hd : 0 < d) {U V : Set (Vec d)}
    (P : LocalSegmentPrimitive U U) (hU : MeasurableSet U) (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V)
    {D : ℝ} (hD : 0 < D) (hVD : HasEuclideanDiameterLE V D) :
    ∃ A : HilbertVectorLp U 1 →ₗ[ℝ] ScalarLp U 1,
      ∀ F : HilbertVectorLp U 1, (⇑(A F) : Vec d → ℝ) =ᵐ[volumeOn U]
        P.toFun (fun x => (F x).toVec) := by
  let N (F : HilbertVectorLp U 1) := fun x => (F x).toVec
  have hi (F : HilbertVectorLp U 1) := integrableNativeFieldOn_of_hilbertLp F
  let hm (F : HilbertVectorLp U 1) : MemLp (P.toFun (N F)) 1 (volumeOn U) :=
    memLp_one_iff_integrable.mpr (P.integrableOn_apply hd hU hU Subset.rfl hUV hV hD hVD (hi F))
  let A (F : HilbertVectorLp U 1) : ScalarLp U 1 := (hm F).toLp _
  have hA (F : HilbertVectorLp U 1) : (⇑(A F) : Vec d → ℝ) =ᵐ[volumeOn U] P.toFun (N F) :=
    (hm F).coeFn_toLp
  have hs (F G : HilbertVectorLp U 1) : A (F - G) = A F - A G := by
    have hn : N (F - G) =ᵐ[volumeOn U] N F - N G := by
      filter_upwards [Lp.coeFn_sub F G] with x hx
      dsimp only [N, Pi.sub_apply] at *
      rw [hx]
      rfl
    apply Lp.ext
    filter_upwards [hA (F - G), hA F, hA G, Lp.coeFn_sub (A F) (A G),
      P.sub_ae (hi F) (hi G)] with x hdx hFx hGx hL hx
    simp only [Pi.sub_apply] at *
    rw [hdx, P.congr_ae hn, hx, hL, hFx, hGx]
  have hsmul (b : ℝ) (F : HilbertVectorLp U 1) : A (b • F) = b • A F := by
    have hn : N (b • F) =ᵐ[volumeOn U] b • N F := by
      filter_upwards [Lp.coeFn_smul b F] with x hx
      dsimp only [N, Pi.smul_apply] at *
      rw [hx]
      rfl
    apply Lp.ext
    filter_upwards [hA (b • F), hA F, Lp.coeFn_smul b (A F),
      P.smul_ae b (hi F)] with x hbx hFx hL hx
    simp only [Pi.smul_apply] at *
    rw [hbx, P.congr_ae hn, hx, hL, hFx]
  refine ⟨{ toFun := A, map_smul' := hsmul, map_add' := ?_ }, hA⟩
  intro F G
  have h := hs (F + G) G
  rw [add_sub_cancel_right, eq_sub_iff_add_eq] at h
  exact h.symm

/-- The full scalar homotopy on round annuli, bundled as a linear map
and given by a pointwise representative with a uniform Riesz bound. -/
theorem exists_annular_segmentOperator {d : ℕ} (hd : 1 < d) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      let U := roundAnnulus c (R * a) R
      ∃ (Q : LocalSegmentPrimitive U U) (A : HilbertVectorLp U 1 →ₗ[ℝ] ScalarLp U 1),
        Q.bound = C ∧
        (∀ F : HilbertVectorLp U 1, (⇑(A F) : Vec d → ℝ) =ᵐ[volumeOn U]
          Q.toFun (fun x => (F x).toVec)) ∧
        ∀ u : H1Function U, Q.toFun u.grad =ᵐ[volumeOn U] fun x => integralAverage U u - u x := by
  obtain ⟨C, hC, h⟩ := exists_annular_segmentPrimitive hd ha₀ ha₁
  refine ⟨C, hC, ?_⟩
  intro c R hR U
  obtain ⟨Q, hQ, hg⟩ := h c hR
  obtain ⟨A, hA⟩ := Q.exists_linearMap (by omega)
    (isOpen_roundAnnulus c (R * a) R).measurableSet (isOpenBoundedConvexDomain_euclideanBall c hR)
    (fun _ hx => (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr hx.2)
    (by positivity) (hasEuclideanDiameterLE_euclideanBall c hR)
  exact ⟨Q, A, hQ, hA, hg⟩

end IsotropicDrift.Foundations.Bogovskii
