/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
import IsotropicDrift.Foundations.Flattening.L2Operator
import PDEFoundation.Sobolev.H1.GraphPairing
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Hilbert adjoint of a representative field map

A bounded linear update on native vector fields has a canonical
Hilbert-space realization. Its adjoint has the integral pairing and
inherits the operator norm estimate.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)}

private theorem gradMemLpOn_native (u : HilbertVectorLp U 2) :
    GradMemLpOn U 2 (fun x => (u x).toVec) := by
  apply gradMemLpOn_iff_memLp_toHilbertVecField.mpr
  have he : toHilbertVecField (fun x => (u x).toVec) = ⇑u := funext fun x => Vec.toHilbertVec_toVec (u x)
  rw [he]
  exact Lp.memLp u

private theorem eLpNorm_native_eq (u : HilbertVectorLp U 2) :
    vecLpNorm 2 U (fun x => (u x).toVec) = ‖u‖ₑ := by
  rw [Lp.enorm_def]
  exact eLpNorm_congr_norm_ae
    (gradMemLpOn_native u).memLp_vecEuclideanNorm.aestronglyMeasurable
    (Lp.aestronglyMeasurable u) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), HilbertVec.norm_eq_vecEuclideanNorm])

/-- Lift a bounded representative formula to a continuous linear map on
the Hilbert classes, with its exact almost-everywhere characterization. -/
theorem exists_fillHilbertOperator
    (L : (Vec d → Vec d) → Vec d → Vec d)
    (hCongr : ∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z → Y =ᵐ[volumeOn U] Z → L Y =ᵐ[volumeOn U] L Z)
    (hLinear : ∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z → ∀ c : ℝ,
      L (Y + c • Z) =ᵐ[volumeOn U] L Y + c • L Z)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ Y, VecMemLp 2 U Y → VecMemLp 2 U (L Y) ∧ vecLpNorm 2 U (L Y) ≤
      ENNReal.ofReal C * vecLpNorm 2 U Y) :
    ∃ T : HilbertVectorLp U 2 →L[ℝ] HilbertVectorLp U 2,
      ‖T‖ ≤ C ∧ ∀ Y : Vec d → Vec d, ∀ hY : GradMemLpOn U 2 Y,
        ⇑(T hY.toHilbertVectorLp) =ᵐ[volumeOn U] toHilbertVecField (L Y) := by
  let N := fun (u : HilbertVectorLp U 2) x => (u x).toVec
  let P := fun u => toHilbertVecField (L (N u))
  have hm (u : HilbertVectorLp U 2) : VecMemLp 2 U (N u) := gradMemLpOn_native u
  have hmem (u : HilbertVectorLp U 2) : MemLp (P u) 2 (volumeOn U) :=
    gradMemLpOn_iff_memLp_toHilbertVecField.mp (hBound _ (hm u)).1
  have hzero : L 0 =ᵐ[volumeOn U] 0 := by
    have h0 : VecMemLp 2 U 0 := fun _ => MemLp.zero
    have h := hLinear 0 0 h0 h0 1
    filter_upwards [h] with x hx
    simp only [one_smul, add_zero, Pi.add_apply] at hx
    exact left_eq_add.mp hx
  have hsub (u v : HilbertVectorLp U 2) : P (u - v) =ᵐ[volumeOn U] P u - P v := by
    have he : N (u - v) =ᵐ[volumeOn U] N u + (-1 : ℝ) • N v := by
      filter_upwards [Lp.coeFn_sub u v] with x hx
      change ((u - v) x).toVec = (u x).toVec + (-1 : ℝ) • (v x).toVec
      rw [hx, Pi.sub_apply, neg_one_smul, ← sub_eq_add_neg]
      rfl
    have h : VecMemLp 2 U (N u + (-1 : ℝ) • N v) :=
      fun i => (hm u i).add ((hm v i).const_mul _)
    have h' := (hCongr _ _ (hm (u - v)) h he).trans (hLinear _ _ (hm u) (hm v) (-1))
    filter_upwards [h'] with x hx
    change (L (N (u - v)) x).toHilbertVec = (L (N u) x).toHilbertVec - (L (N v) x).toHilbertVec
    change L (N (u - v)) x = L (N u) x + (-1 : ℝ) • L (N v) x at hx
    rw [hx, neg_one_smul, ← sub_eq_add_neg]
    rfl
  have hsmul (c : ℝ) (u : HilbertVectorLp U 2) : P (c • u) =ᵐ[volumeOn U] c • P u := by
    have he : N (c • u) =ᵐ[volumeOn U] 0 + c • N u := by
      filter_upwards [Lp.coeFn_smul c u] with x hx
      change ((c • u) x).toVec = (0 : Vec d) + c • (u x).toVec
      rw [hx, Pi.smul_apply, zero_add]
      rfl
    have h : VecMemLp 2 U (0 + c • N u) :=
      fun i => by simpa only [zero_add, Pi.smul_apply, smul_eq_mul] using (hm u i).const_mul c
    have h0 : VecMemLp 2 U 0 := fun _ => MemLp.zero
    have h' := (hCongr _ _ (hm (c • u)) h he).trans (hLinear _ _ h0 (hm u) c)
    filter_upwards [h', hzero] with x hx h0x
    change (L (N (c • u)) x).toHilbertVec = c • (L (N u) x).toHilbertVec
    change L (N (c • u)) x = L 0 x + c • L (N u) x at hx
    rw [hx, h0x, Pi.zero_apply, zero_add]
    rfl
  have hb (u : HilbertVectorLp U 2) : eLpNorm (P u) 2 (volumeOn U) ≤ ENNReal.ofReal C * ‖u‖ₑ := by
    have hg := (hBound _ (hm u)).1
    have hmeas : AEStronglyMeasurable (L (N u)) (volumeOn U) :=
      (AEMeasurable.of_eval fun i => (hg i).aemeasurable).aestronglyMeasurable
    rw [show eLpNorm (P u) 2 (volumeOn U) = vecLpNorm 2 U (L (N u)) from
      eLpNorm_toHilbertVecField_eq _ 2 _ hmeas, ← eLpNorm_native_eq u]
    exact (hBound _ (hm u)).2
  let T := Foundations.Flattening.liftL2Operator P hmem hsub hsmul hb
  have hTa (u : HilbertVectorLp U 2) : ⇑(T u) =ᵐ[volumeOn U] P u :=
    Foundations.Flattening.liftL2Operator_apply_ae P hmem hsub hsmul hb u
  refine ⟨T, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro u
    rw [Lp.norm_def, eLpNorm_congr_ae (hTa u)]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) (hb u)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, toReal_enorm] at h
  · intro Y hY
    have he : N hY.toHilbertVectorLp =ᵐ[volumeOn U] Y := by
      filter_upwards [hY.coeFn_toHilbertVectorLp] with x hx
      exact (congrArg HilbertVec.toVec hx).trans (HilbertVec.toVec_toHilbertVec (Y x))
    exact (hTa _).trans ((hCongr _ _ (hm _) hY he).mono
      (fun _ h => congrArg Vec.toHilbertVec h))

/-- The native representative of the Hilbert adjoint on square-integrable inputs. -/
@[expose] noncomputable def fillAdjointL2 (T : HilbertVectorLp U 2 →L[ℝ] HilbertVectorLp U 2)
    (Y : Vec d → Vec d) : Vec d → Vec d :=
  open scoped Classical in
  if hY : GradMemLpOn U 2 Y then fun x => (T.adjoint hY.toHilbertVectorLp x).toVec else 0

/-- The Hilbert adjoint obeys the Euclidean field norm estimate. -/
theorem fillAdjointL2_norm (T : HilbertVectorLp U 2 →L[ℝ] HilbertVectorLp U 2)
    {C : ℝ} (hC : ‖T‖ ≤ C) {Y : Vec d → Vec d} (hY : GradMemLpOn U 2 Y) :
    VecMemLp 2 U (fillAdjointL2 T Y) ∧
      vecLpNorm 2 U (fillAdjointL2 T Y) ≤ ENNReal.ofReal C * vecLpNorm 2 U Y := by
  rw [fillAdjointL2, dite_eq_left hY]
  refine ⟨gradMemLpOn_native _, ?_⟩
  rw [eLpNorm_native_eq]
  have h := (T.adjoint.le_opNorm hY.toHilbertVectorLp).trans
    (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.adjoint.norm_map T).trans_le hC) (norm_nonneg _))
  have hEq : vecLpNorm 2 U Y = ‖hY.toHilbertVectorLp‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hY.coeFn_toHilbertVectorLp]
    exact (eLpNorm_toHilbertVecField_eq _ 2 _
      (AEMeasurable.of_eval fun i => (hY i).aemeasurable).aestronglyMeasurable).symm
  rw [hEq, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul ((norm_nonneg T).trans hC)]
  exact ENNReal.ofReal_le_ofReal h

/-- Integral pairing for the Hilbert adjoint and the original representative formula. -/
theorem fillAdjointL2_pairing
    {L : (Vec d → Vec d) → Vec d → Vec d} {T : HilbertVectorLp U 2 →L[ℝ] HilbertVectorLp U 2}
    (hT : ∀ Y : Vec d → Vec d, ∀ hY : GradMemLpOn U 2 Y,
      ⇑(T hY.toHilbertVectorLp) =ᵐ[volumeOn U] toHilbertVecField (L Y))
    {Y Z : Vec d → Vec d} (hY : GradMemLpOn U 2 Y) (hZ : GradMemLpOn U 2 Z) :
    (∫ x in U, vecDot (L Y x) (Z x)) =
      ∫ x in U, vecDot (Y x) (fillAdjointL2 T Z x) := by
  rw [fillAdjointL2, dite_eq_left hZ,
    setIntegral_vecDot_eq_inner_of_ae_eq _ _ _ _ (hT Y hY) hZ.coeFn_toHilbertVectorLp,
    setIntegral_vecDot_eq_inner_of_ae_eq _ (T.adjoint hZ.toHilbertVectorLp) _ _
      hY.coeFn_toHilbertVectorLp]
  · exact (T.adjoint_inner_right _ _).symm
  · exact Eventually.of_forall fun x => (Vec.toHilbertVec_toVec _).symm

end IsotropicDrift.Construction

end
