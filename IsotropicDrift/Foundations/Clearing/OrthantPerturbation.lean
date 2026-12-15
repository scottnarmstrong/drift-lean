/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.OrthantOperator
public import IsotropicDrift.Foundations.Clearing.FieldMultiplier
public import IsotropicDrift.Foundations.Clearing.ProjectionAbsorption
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Absorption of the crescent coefficient error

Section 4 of an earlier version, proof step `e.annular.8`.
Use the common projection on the energy and higher-exponent spaces.
The higher-exponent fixed point is identified with the gradient of the
original energy solution.
-/

public section

open Set MeasureTheory PDE Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open Poincare Neumann

variable {d : ℕ}

private theorem memLp_toVec {U : Set (Vec d)} {p : ℝ≥0∞} (F : HilbertVectorLp U p) :
    GradMemLpOn U p (fun x => (F x).toVec) := by
  apply gradMemLpOn_iff_memLp_toHilbertVecField.mpr
  rw [show toHilbertVecField (fun x => (F x).toVec) = ⇑F from
    funext (fun x => Vec.toHilbertVec_toVec (F x))]
  exact MeasureTheory.Lp.memLp F

/-- Pointwise multiplication realizes the coefficient operator on native fields. -/
theorem multiplier_toLp_eq {U : Set (Vec d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A : Vec d → (Vec d →L[ℝ] Vec d)} (hA : AEStronglyMeasurable A (volumeOn U))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v)
    {G : Vec d → Vec d} (hG : GradMemLpOn U p G) :
    ∃ h : GradMemLpOn U p (fun x => A x (G x)),
      h.toHilbertVectorLp = fieldMultiplier A hA hδ hbound hG.toHilbertVectorLp := by
  let V := fieldMultiplier A hA hδ hbound hG.toHilbertVectorLp
  have hv : ⇑V =ᵐ[volumeOn U] fun x => (A x (G x)).toHilbertVec := by
    refine (fieldMultiplier_ae_eq hA hδ hbound _).trans ?_
    filter_upwards [hG.coeFn_toHilbertVectorLp] with x hx
    rw [hx]
    rfl
  have h : GradMemLpOn U p (fun x => A x (G x)) := fun i =>
    (memLp_toVec V i).ae_eq (hv.mono fun _ hx => congrArg (fun w : HilbertVec d => w i) hx)
  exact ⟨h, MeasureTheory.Lp.ext (h.coeFn_toHilbertVectorLp.trans hv.symm)⟩

private theorem add_toHilbertVectorLp {U : Set (Vec d)} {p : ℝ≥0∞}
    {F G : Vec d → Vec d} (hF : GradMemLpOn U p F) (hG : GradMemLpOn U p G) :
    let h : GradMemLpOn U p (F + G) := fun i => (hF i).add (hG i)
    h.toHilbertVectorLp = hF.toHilbertVectorLp + hG.toHilbertVectorLp := by
  intro h
  apply MeasureTheory.Lp.ext
  filter_upwards [h.coeFn_toHilbertVectorLp, hF.coeFn_toHilbertVectorLp,
    hG.coeFn_toHilbertVectorLp, Lp.coeFn_add hF.toHilbertVectorLp hG.toHilbertVectorLp]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.add_apply, h₂, h₃]
  rfl

/-- For every finite output exponent at least two, sufficiently small
Euclidean coefficient errors preserve the gradient estimate on the
straightened orthant shell. -/
theorem exists_perturbed_gradient_bound_on_orthantShell (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p) :
    ∃ δ > 0, ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (I : Finset (Fin d)),
      let U := orthantShell I 2
      ∀ {A : Vec d → (Vec d →L[ℝ] Vec d)},
        AEStronglyMeasurable A (volumeOn U) →
        (∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v) →
        ∀ (u : H1Function U) {F : Vec d → Vec d},
        GradMemLpOn U (ENNReal.ofReal p) F →
        (∀ w : H1Function U, (∫ x in U, vecDot (u.grad x) (w.grad x)) =
          ∫ x in U, vecDot (F x + A x (u.grad x)) (w.grad x)) →
        GradMemLpOn U (ENNReal.ofReal p) u.grad ∧
          eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn U) ≤
            C * eLpNorm (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p) (volumeOn U) := by
  have hp₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp₂⟩
  obtain ⟨B, hB, hProj⟩ := exists_orthantProjection hd hp
  let D := max 1 B
  have hD : 1 ≤ D := le_max_left _ _
  let δ := 1 / (2 * D)
  have hδ : 0 < δ := div_pos zero_lt_one (by positivity)
  have hδ₂ : δ ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    linarith only [hD]
  have hBδ : B * δ ≤ 1 / 2 := by
    calc
      _ ≤ D * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
      _ = _ := by dsimp only [δ]; field_simp
  refine ⟨δ, hδ, ENNReal.ofReal (2 * B), ENNReal.ofReal_lt_top,
    fun I A hA hbound u F hF hu => ?_⟩
  let U := orthantShell I 2
  obtain ⟨P, hP, hJ⟩ := hProj I
  let J : HilbertVectorLp U (ENNReal.ofReal p) →L[ℝ] HilbertVectorLp U 2 := lpInclusion hp
  let P₂ := energyProjection U
  let M := fieldMultiplier (p := ENNReal.ofReal p) A hA hδ.le hbound
  let M₂ := fieldMultiplier (p := 2) A hA hδ.le hbound
  let T := P.comp M
  let S := P₂.comp M₂
  have hT : ‖T‖ ≤ 1 / 2 :=
    (P.opNorm_comp_le M).trans ((mul_le_mul hP (norm_fieldMultiplier_le hA hδ.le hbound)
      (norm_nonneg _) hB).trans hBδ)
  have hS : ‖S‖ ≤ 1 / 2 :=
    (P₂.opNorm_comp_le M₂).trans ((mul_le_mul (norm_energyProjection_le U)
      (norm_fieldMultiplier_le hA hδ.le hbound) (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul]; exact hδ₂))
  have hcomm : J.comp T = S.comp J := by
    change J.comp (P.comp M) = (P₂.comp M₂).comp J
    rw [← ContinuousLinearMap.comp_assoc, hJ, ContinuousLinearMap.comp_assoc,
      lpInclusion_comp_fieldMultiplier hp hA hδ.le hbound, ← ContinuousLinearMap.comp_assoc]
  let y : HilbertVectorLp U 2 := u.gradMemL2.toHilbertVectorLp
  let f : HilbertVectorLp U (ENNReal.ofReal p) := hF.toHilbertVectorLp
  have hF₂ : GradMemLpOn U 2 F := fun i => (hF i).mono_exponent hp₂
  obtain ⟨hE₂, hE⟩ := multiplier_toLp_eq hA hδ.le hbound u.gradMemL2
  have hG : GradMemLpOn U 2 (F + fun x => A x (u.grad x)) := fun i => (hF₂ i).add (hE₂ i)
  have hSol : IsWeakSolution u 0 (F + fun x => A x (u.grad x)) := by
    refine ⟨MemLp.zero, hG, fun w => ?_⟩
    simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_add, Pi.add_apply] using hu w
  have hy : y = J (P f) + S y := by
    have h := (energyProjection_eq_gradient hSol).symm
    have he : hSol.2.1.toHilbertVectorLp = hF₂.toHilbertVectorLp + hE₂.toHilbertVectorLp :=
      add_toHilbertVectorLp hF₂ hE₂
    rw [he, hE, map_add, ← lpInclusion_eq_native_field hp hF hF₂] at h
    change y = P₂ (J f) + S y at h
    rw [show P₂ (J f) = J (P f) from (DFunLike.congr_fun hJ f).symm] at h
    exact h
  obtain ⟨x, hx, hnorm⟩ := exists_lift_of_compatible_contractions J T S hT hS hcomm (P f) y hy
  have ha : ⇑x =ᵐ[volumeOn U] toHilbertVecField u.grad := by
    have he₂ : (lpInclusion hp x : Vec d → HilbertVec d) = ⇑y :=
      congrArg (fun v : HilbertVectorLp U 2 => (v : Vec d → HilbertVec d)) hx
    have he : (x : Vec d → HilbertVec d) = (y : Vec d → HilbertVec d) :=
      (lpInclusion_coeFn hp x).symm.trans he₂
    exact he ▸ u.gradMemL2.coeFn_toHilbertVectorLp
  have huP : GradMemLpOn U (ENNReal.ofReal p) u.grad := fun i =>
    (memLp_toVec x i).ae_eq (ha.mono fun _ h => congrArg (fun v : HilbertVec d => v i) h)
  have he : huP.toHilbertVectorLp = x :=
    Lp.ext (huP.coeFn_toHilbertVectorLp.trans ha.symm)
  have hk : ‖huP.toHilbertVectorLp‖ ≤ (2 * B) * ‖hF.toHilbertVectorLp‖ := by
    rw [he]
    exact hnorm.trans ((mul_le_mul_of_nonneg_left ((P.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hP (norm_nonneg _))) (by norm_num)).trans_eq (mul_assoc _ _ _).symm)
  refine ⟨huP, (ENNReal.toReal_le_toReal huP.memLp_vecEuclideanNorm.eLpNorm_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.memLp_vecEuclideanNorm.eLpNorm_lt_top.ne)).mp ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * B)]
  simpa only [GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm] using hk

end IsotropicDrift.Foundations.Clearing
