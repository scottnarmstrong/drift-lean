/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.NeumannResponse
public import IsotropicDrift.Foundations.SweepCore.MotionGeometry
import PDEFoundation.Sobolev.W1p.LinearChangeAffine

/-!
# Covariance of the Neumann contribution

For the solve in Section 8, the gradient class is carried by the
linear part of a motion. This follows by pushing forward every weak
test and using the uniqueness of the chosen gradient class.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction Neumann

variable {d : ℕ} {O : Mat d} (hO : Homogenization.IsSignedPermutationMatrix O)
variable (z : Fin d → ℤ)

local notation "T" => sweepMotion hO z

private theorem orthoProof {M : Mat d} (hM : Homogenization.IsSignedPermutationMatrix M) :
    M.transpose * M = 1 := hM.transpose_mul_self

private theorem signedTranspose (hO : Homogenization.IsSignedPermutationMatrix O) :
    Homogenization.IsSignedPermutationMatrix O.transpose := hO.transpose

private theorem transposeAction_orthoEquiv (x : Vec d) :
    transposeAction (orthoEquiv O (orthoProof hO)) x = matVecMul O x := by
  funext i
  rw [transposeAction_apply, orthoEquiv_apply, vecDot_mulVec_transpose', vecDot_basisVec_right]
  rfl

private theorem orthoEquiv_transpose_symm :
    orthoEquiv O.transpose (orthoProof (signedTranspose hO)) =
      (orthoEquiv O (orthoProof hO)).symm := by
  ext x i
  rw [orthoEquiv_apply, orthoEquiv_symm_apply, Matrix.transpose_transpose]

private theorem transposeAction_orthoEquiv_symm (x : Vec d) :
    transposeAction (orthoEquiv O (orthoProof hO)).symm x = matVecMul O.transpose x := by
  rw [← orthoEquiv_transpose_symm hO]
  exact transposeAction_orthoEquiv (signedTranspose hO) x

private theorem exists_push_sweepMotion {U : Set (Vec d)} (u : H1Function U) :
    ∃ v : H1Function (T '' U), (∀ x, v (T x) = u x) ∧
      (∀ x, v.grad (T x) = matVecMul O (u.grad x)) := by
  let e := (orthoEquiv O (orthoProof hO)).symm
  let b := latticePoint z
  have he : (fun x => e x + b) = T := by
    funext x
    rw [sweepMotion_apply hO z]
    rfl
  let v : W1pFunction (T '' U) 2 := (u.toW1pFunction.affinePush (by norm_num) e b).congrSet
    (congrArg (fun f : Vec d → Vec d => f '' U) he)
  have he' (x : Vec d) : e.symm (T x - b) = x := by
    rw [← congrFun he x, add_sub_cancel_right, e.symm_apply_apply]
  refine ⟨v.toH1Function, ?_, ?_⟩
  · intro x
    change v.toFun (T x) = u.toFun x
    unfold v
    rw [W1pFunction.congrSet_toFun, W1pFunction.affinePush_toFun, he']
    rfl
  · intro x
    change v.grad (T x) = matVecMul O (u.grad x)
    unfold v
    rw [W1pFunction.congrSet_grad, W1pFunction.affinePush_grad, he']
    exact transposeAction_orthoEquiv hO _

private theorem exists_pull_sweepMotion {U : Set (Vec d)} (u : H1Function (T '' U)) :
    ∃ v : H1Function U, (∀ x, v x = u (T x)) ∧
      (∀ x, v.grad x = matVecMul O.transpose (u.grad (T x))) := by
  let e := orthoEquiv O (orthoProof hO)
  let b := -e (latticePoint z)
  have he : (fun x => e x + b) = (T).symm := by
    funext x
    rw [sweepMotion_symm_apply hO z]
    change e x - e (latticePoint z) = e (x - latticePoint z)
    exact (e.map_sub x (latticePoint z)).symm
  have hU : (fun x => e x + b) '' (T '' U) = U := by
    rw [he, ← Set.image_comp]
    exact Set.image_congr (fun x _ => (T).symm_apply_apply x) |>.trans (Set.image_id U)
  let v : W1pFunction U 2 := (u.toW1pFunction.affinePush (by norm_num) e b).congrSet hU
  have he' (x : Vec d) : e.symm (x - b) = T x := by
    rw [sweepMotion_apply hO z]
    change e.symm (x - -e (latticePoint z)) = e.symm x + latticePoint z
    rw [sub_neg_eq_add, map_add, e.symm_apply_apply]
  refine ⟨v.toH1Function, ?_, ?_⟩
  · intro x
    change v.toFun x = u.toFun (T x)
    unfold v
    rw [W1pFunction.congrSet_toFun, W1pFunction.affinePush_toFun, he']
    rfl
  · intro x
    change v.grad x = matVecMul O.transpose (u.grad (T x))
    unfold v
    rw [W1pFunction.congrSet_grad, W1pFunction.affinePush_grad, he']
    exact transposeAction_orthoEquiv_symm hO _

private theorem actScalar_sweepMotion (g : Vec d → ℝ) (x : Vec d) :
    actScalar O z g (T x) = g x := by
  unfold actScalar
  rw [← sweepMotion_symm_apply hO z, Homeomorph.symm_apply_apply]

private theorem exists_weakSolution_sweepMotion {U : Set (Vec d)} {u : H1Function U} {g : Vec d → ℝ}
    (hu : IsWeakSolution u g 0) :
    ∃ v : H1Function (T '' U), IsWeakSolution v (actScalar O z g) 0 ∧
      ∀ x, v.grad (T x) = matVecMul O (u.grad x) := by
  obtain ⟨v, _, hgrad⟩ := exists_push_sweepMotion hO z u
  refine ⟨v, ⟨?_, fun _ => MemLp.zero, fun q => ?_⟩, hgrad⟩
  · let e := (T).toMeasurableEquiv
    have hm := (MeasurePreserving.symm e (measurePreserving_sweepMotion hO z))
    have hr := hm.restrict_image_emb e.symm.measurableEmbedding (T '' U)
    have hU : (T).symm '' (T '' U) = U := by
      rw [← Set.image_comp]
      exact Set.image_congr (fun x _ => (T).symm_apply_apply x) |>.trans (Set.image_id U)
    change MeasurePreserving (T).symm (volumeOn (T '' U)) (volumeOn ((T).symm '' (T '' U))) at hr
    rw [hU] at hr
    have h := hu.1.comp_measurePreserving hr
    unfold actScalar
    simpa only [Function.comp_def, sweepMotion_symm_apply hO z] using h
  · obtain ⟨p, hp, hpg⟩ := exists_pull_sweepMotion hO z q
    have hs := hu.2.2 p
    simp only [Pi.zero_apply, show ∀ v : Vec d, vecDot 0 v = 0 from fun v => by simp [vecDot],
      integral_zero, add_zero] at hs ⊢
    let m := measurePreserving_sweepMotion hO z
    rw [m.setIntegral_image_emb (T).measurableEmbedding, m.setIntegral_image_emb
        (T).measurableEmbedding]
    simp_rw [hgrad, actScalar_sweepMotion hO z]
    simp_rw [hp, hpg] at hs
    have hdot (x : Vec d) : vecDot (matVecMul O (u.grad x)) (q.grad (T x)) =
        vecDot (u.grad x) (matVecMul O.transpose (q.grad (T x))) :=
      (vecDot_mulVec_transpose' O (u.grad x) (q.grad (T x))).symm
    simpa only [hdot] using hs

private theorem weakSolution_congr_domain {U V : Set (Vec d)} (h : U = V)
    {g : Vec d → ℝ} {u : H1Function U} (hu : IsWeakSolution u g 0) :
    ∃ v : H1Function V, IsWeakSolution v g 0 ∧ v.grad = u.grad := by
  subst V
  exact ⟨u, hu, rfl⟩

/-- The selected Neumann gradient of any compatible scalar datum obeys
the signed-permutation and lattice-translation action. -/
theorem sweepNeumannResponse_covariant {c : Vec d} {R : ℝ} (hR : 0 < R)
    {g : Vec d → ℝ} {u : H1Function (euclideanBall c R)} (hu : IsWeakSolution u g 0) :
    sweepNeumannResponse (T c) R (actScalar O z g) =ᵐ[volume]
      actVec O z (sweepNeumannResponse c R g) := by
  let U := euclideanBall c R
  let V := euclideanBall (T c) R
  have hUV := sweepMotion_image_euclideanBall hO z c hR
  obtain ⟨v, hv, hvg⟩ := exists_weakSolution_sweepMotion hO z hu
  obtain ⟨w, hw, hwg⟩ := weakSolution_congr_domain hUV hv
  have h₁ := sweepNeumannResponse_eq_grad hR hu
  have h₂ := sweepNeumannResponse_eq_grad hR hw
  have h (x : Vec d) : V.indicator w.grad (T x) = matVecMul O (U.indicator u.grad x) := by
    by_cases hx : x ∈ U
    · have hTx : T x ∈ V := by
        change T x ∈ euclideanBall (T c) R
        rw [← hUV]
        exact mem_image_of_mem _ hx
      rw [indicator_of_mem hTx, indicator_of_mem hx, hwg, hvg]
    · have hTx : T x ∉ V := fun hxV => hx ((T).injective.mem_set_image.mp (hUV.symm ▸ hxV))
      rw [indicator_of_notMem hTx, indicator_of_notMem hx]
      change (0 : Vec d) = O.mulVec 0
      rw [Matrix.mulVec_zero]
  have h₁' : (fun x => matVecMul O (U.indicator u.grad x)) =ᵐ[volume]
      fun x => matVecMul O (sweepNeumannResponse c R g x) :=
    h₁.symm.mono fun _ hx => congrArg (matVecMul O) hx
  have he : ∀ᵐ x ∂volume,
      V.indicator w.grad (T x) = actVec O z (sweepNeumannResponse c R g) (T x) := by
    filter_upwards [h₁'] with x hx
    rw [h x, actVec_sweepMotion hO z, hx]
  have hT := measurePreserving_sweepMotion hO z
  have he' : V.indicator w.grad =ᵐ[volume] actVec O z (sweepNeumannResponse c R g) := by
    have hmap := ((T).measurableEmbedding.ae_map_iff (μ := (volume : Measure (Vec d)))
      (p := fun y => V.indicator w.grad y = actVec O z (sweepNeumannResponse c R g) y)).mpr he
    rw [hT.map_eq] at hmap
    exact hmap
  exact h₂.trans he'

end IsotropicDrift.Foundations.SweepCore
