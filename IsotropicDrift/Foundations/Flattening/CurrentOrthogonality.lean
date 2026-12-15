/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.CurrentDuality
import IsotropicDrift.Foundations.Flattening.SegmentIdentity
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# Orthogonality of a single-ball current correction

The correction is tested against a local Sobolev gradient by extending
the weighted scalar correction by zero.
-/

public section

open Filter Function MeasureTheory Set PDE PDE.Ch4Infra InnerProductSpace

namespace IsotropicDrift.Foundations.Flattening

/-- The weak divergence relation in the sign convention of l.flattening(ii). -/
@[expose] def SatisfiesCurrentEquation {d : ℕ} {Ω : Set (Vec d)}
    (q : HilbertVectorLp Ω 2) (f : ScalarLp Ω 2) : Prop :=
  ∀ h : H10Function Ω,
    (∫ x in Ω, vecDot (q x).toVec (h.toH1Function.grad x)) =
      ∫ x in Ω, f x * h.toH1Function x

namespace SamplingFamily

variable {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} {C₁ : ℝ}
variable [Fintype ι] (A : SamplingFamily d ι Ω C₁)

private theorem dot_indicator_right {L : Set (Vec d)} (F Y : Vec d → Vec d) :
    (fun x => vecDot (F x) (L.indicator Y x)) =
      L.indicator (fun x => vecDot (F x) (Y x)) := by
  funext x
  by_cases hx : x ∈ L
  · simp only [indicator_of_mem hx]
  · simp [indicator_of_notMem hx, vecDot]

/-- The single-ball adjoint term annihilates all Sobolev gradients on the ball. -/
theorem localCurrent_pairing_eq_zero (hd : 0 < d) (hΩ : IsOpen Ω) (i : ι)
    {S : HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2}
    {B : HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2}
    (hS : ∀ Y, ⇑(S Y) =ᵐ[volumeOn Ω] toHilbertVecField (A.localGradient i fun x => (Y x).toVec))
    (hB : ∀ Y, ⇑(B Y) =ᵐ[volumeOn Ω] A.localValue i fun x => (Y x).toVec)
    (q : HilbertVectorLp Ω 2) (f : ScalarLp Ω 2) (hq : SatisfiesCurrentEquation q f)
    (v : H1Function (A.ball i)) :
    (∫ x in A.ball i, vecDot ((currentLinearMap S B (q, f) x).toVec) (v.grad x)) = 0 := by
  let L := A.ball i
  have hL : IsOpen L := isOpen_euclideanBall _ _
  have hLU : L ⊆ Ω := A.ball_subset i
  let V := L.indicator v.grad
  have hre : (volumeOn Ω).restrict L = volumeOn L := Measure.restrict_restrict_of_subset hLU
  have hv : MemLp (L.indicator (toHilbertVecField v.grad)) 2 (volumeOn Ω) := by
    rw [memLp_indicator_iff_restrict hL.measurableSet, hre]
    exact gradMemLpOn_iff_memLp_toHilbertVecField.mp v.gradMemL2
  let Y : HilbertVectorLp Ω 2 := hv.toLp _
  have hY : ⇑Y =ᵐ[volumeOn Ω] toHilbertVecField V := by
    refine hv.coeFn_toLp.mono fun x hx => ?_
    rw [hx]
    change L.indicator (toHilbertVecField v.grad) x = (L.indicator v.grad x).toHilbertVec
    by_cases hxL : x ∈ L
    · simp only [indicator_of_mem hxL, toHilbertVecField]
    · rw [indicator_of_notMem hxL, indicator_of_notMem hxL,
        ← Internal.toHilbert_apply, map_zero]
  have hnative : (fun x => (Y x).toVec) =ᵐ[volumeOn Ω] V :=
    hY.mono fun x hx => by
      change (Y x).toVec = V x
      rw [hx, toHilbertVecField, HilbertVec.toVec_toHilbertVec]
  have hYgrad : (fun x => (Y x).toVec) =ᵐ[volumeOn L] v.grad := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hLU) hnative,
      ae_restrict_mem hL.measurableSet] with x hx h
    rw [hx, show V x = v.grad x from indicator_of_mem h _]
  have hseg : A.segmentOperator i (fun x => (Y x).toVec) =ᵐ[volumeOn L]
      fun x => integralAverage L v - v x := by
    rw [segmentOperator, Bogovskii.segmentPotential_congr_ae hL.measurableSet hYgrad]
    exact segmentPotential_ball_gradient hd (A.center i) (A.radius_pos i) v
  let w := A.correction hL i (integralAverage L v) v
  have hK : tsupport (A.weight i) ⊆ L :=
    (A.weight_tsupport_subset i).trans (A.support_subset i)
  have hw (x : Vec d) (_ : x ∈ L) (hx : x ∉ tsupport (A.weight i)) : w.toFun x = 0 := by
    rw [A.correction_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  let w₀ := toH10OfCompact hL w hK (A.weight_hasCompactSupport i) hw
  let h := w₀.zeroExtend hΩ hL hLU
  have hvalue : h.toH1Function.toFun = L.indicator w.toFun :=
    H10Function.zeroExtend_toFun hΩ hL hLU w₀
  have hgrad : h.toH1Function.grad = L.indicator w.grad :=
    H10Function.zeroExtend_grad hΩ hL hLU w₀
  have hS' : ⇑(S Y) =ᵐ[volumeOn Ω] toHilbertVecField h.toH1Function.grad := by
    filter_upwards [hS Y, hnative, (ae_restrict_iff' hL.measurableSet).mp (hre.symm ▸ hseg)] with
      x hx hy hz
    rw [hx, hgrad, toHilbertVecField, toHilbertVecField]
    by_cases hxL : x ∈ L
    · rw [indicator_of_mem hxL, localGradient, hz hxL, hy, show V x = v.grad x from indicator_of_mem hxL _,
        A.correction_grad]
    · rw [indicator_of_notMem hxL, (A.localOperators_eq_zero_off_ball i _ hxL).1]
  have hB' : ⇑(B Y) =ᵐ[volumeOn Ω] h.toH1Function.toFun := by
    filter_upwards [hB Y, (ae_restrict_iff' hL.measurableSet).mp (hre.symm ▸ hseg)] with x hx hz
    rw [hx, hvalue]
    by_cases hxL : x ∈ L
    · rw [indicator_of_mem hxL, localValue, hz hxL, A.correction_apply]
    · rw [indicator_of_notMem hxL, (A.localOperators_eq_zero_off_ball i _ hxL).2]
  let R := currentLinearMap S B (q, f)
  have hcoe (F : HilbertVectorLp Ω 2) : ⇑F = toHilbertVecField (fun x => (F x).toVec) := by
    funext x
    exact (Vec.toHilbertVec_toVec _).symm
  have hpair := setIntegral_vecDot_eq_inner_of_ae_eq R Y _ _ (hcoe R).eventuallyEq hY
  rw [dot_indicator_right, integral_indicator hL.measurableSet, hre] at hpair
  have hleft := setIntegral_vecDot_eq_inner_of_ae_eq q (S Y) _ _ (hcoe q).eventuallyEq hS'
  have hright : inner ℝ f (B Y) = ∫ x in Ω, f x * h.toH1Function x := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hB'] with x hx
    rw [hx, RCLike.inner_apply', conj_trivial]
  change (∫ x in L, vecDot (R x).toVec (v.grad x)) = 0
  rw [hpair, currentLinearMap_pairing, ← hleft, hright, hq h, sub_self]

end SamplingFamily

end IsotropicDrift.Foundations.Flattening
