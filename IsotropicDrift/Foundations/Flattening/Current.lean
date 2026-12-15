/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.CurrentOrthogonality
import IsotropicDrift.Foundations.Flattening.CurrentEstimate

/-!
# Flattening a current on sampling balls

Part (ii) of Lemma l.flattening, Section 8.
The representative is the adjoint of the explicit gradient
operator minus the adjoint of the explicit value operator.
-/

public section

open Filter Function MeasureTheory Set PDE InnerProductSpace
open scoped BigOperators

namespace IsotropicDrift.Foundations.Flattening

namespace SamplingFamily

variable {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} {C₁ : ℝ}
variable [Fintype ι] (A : SamplingFamily d ι Ω C₁)

private abbrev LocalL2Pair (Ω : Set (Vec d)) :=
  (HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2) ×
    (HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2)

private theorem existsUnique_localL2Pair (hd : 2 ≤ d) (hΩ : MeasurableSet Ω) (i : ι) :
    ∃! P : LocalL2Pair Ω,
      (∀ Y, ⇑(P.1 Y) =ᵐ[volumeOn Ω] toHilbertVecField (A.localGradient i fun x => (Y x).toVec)) ∧
      (∀ Y, ⇑(P.2 Y) =ᵐ[volumeOn Ω] A.localValue i fun x => (Y x).toVec) := by
  obtain ⟨S, B, hS, hB⟩ := A.exists_localL2Operators hd hΩ i
  refine ⟨(S, B), ⟨hS, hB⟩, fun P hP => ?_⟩
  apply Prod.ext
  · exact ContinuousLinearMap.ext fun Y => Lp.ext ((hP.1 Y).trans (hS Y).symm)
  · exact ContinuousLinearMap.ext fun Y => Lp.ext ((hP.2 Y).trans (hB Y).symm)

private noncomputable def localL2Pair (hd : 2 ≤ d) (hΩ : MeasurableSet Ω) (i : ι) :
    LocalL2Pair Ω :=
  (A.existsUnique_localL2Pair hd hΩ i).exists.choose

private theorem localL2Pair_spec (hd : 2 ≤ d) (hΩ : MeasurableSet Ω) (i : ι) :
    (∀ Y, ⇑((A.localL2Pair hd hΩ i).1 Y) =ᵐ[volumeOn Ω]
      toHilbertVecField (A.localGradient i fun x => (Y x).toVec)) ∧
    (∀ Y, ⇑((A.localL2Pair hd hΩ i).2 Y) =ᵐ[volumeOn Ω]
      A.localValue i fun x => (Y x).toVec) :=
  (A.existsUnique_localL2Pair hd hΩ i).exists.choose_spec

/-- The canonical current representative from the sampling balls and cutoffs,
as a single real-linear map on the ambient current and forcing spaces. -/
noncomputable def currentRepresentative (hd : 2 ≤ d) (hΩ : MeasurableSet Ω) :
    HilbertVectorLp Ω 2 × ScalarLp Ω 2 →ₗ[ℝ] HilbertVectorLp Ω 2 :=
  currentLinearMap (gradientL2 fun i => (A.localL2Pair hd hΩ i).1)
    (valueL2 fun i => (A.localL2Pair hd hΩ i).2)

/-- The current is uniquely characterized by the functional in the manuscript,
expressed in terms of the literal segment integrals. -/
theorem currentRepresentative_characterization (hd : 2 ≤ d) (hΩ : MeasurableSet Ω)
    (q : HilbertVectorLp Ω 2) (f : ScalarLp Ω 2) (J : HilbertVectorLp Ω 2) :
    J = A.currentRepresentative hd hΩ (q, f) ↔
      ∀ Y : HilbertVectorLp Ω 2,
        inner ℝ J Y =
          (∫ x in Ω, vecDot (q x).toVec (A.gradientOperator (fun y => (Y y).toVec) x)) -
            ∫ x in Ω, f x * A.valueOperator (fun y => (Y y).toVec) x := by
  let G := gradientL2 fun i => (A.localL2Pair hd hΩ i).1
  let B := valueL2 fun i => (A.localL2Pair hd hΩ i).2
  have hG := A.gradientL2_apply_ae _ (fun i => (A.localL2Pair_spec hd hΩ i).1)
  have hB := A.valueL2_apply_ae _ (fun i => (A.localL2Pair_spec hd hΩ i).2)
  rw [currentRepresentative, currentLinearMap_characterization]
  apply forall_congr'
  intro Y
  have hq : ⇑q = toHilbertVecField (fun x => (q x).toVec) := by
    funext x
    exact (Vec.toHilbertVec_toVec _).symm
  have hleft := setIntegral_vecDot_eq_inner_of_ae_eq q (G Y) _ _ hq.eventuallyEq (hG Y)
  have hright : inner ℝ f (B Y) = ∫ x in Ω, f x * A.valueOperator (fun y => (Y y).toVec) x := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hB Y] with x hx
    change inner ℝ (f x) (B Y x) = _
    rw [hx, RCLike.inner_apply', conj_trivial]
  rw [hleft, ← hright]

end SamplingFamily

/-- Flattening preserves the weak current equation through local
gradient-orthogonal corrections, with the localized weighted norm estimate. -/
theorem flattening_ii (d : ℕ) (hd : 3 ≤ d) (C₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] {Ω : Set (Vec d)}, IsOpen Ω →
        ∀ A : SamplingFamily d ι Ω C₁,
          ∃ Q : HilbertVectorLp Ω 2 × ScalarLp Ω 2 →ₗ[ℝ] HilbertVectorLp Ω 2,
            (∀ (q q' : HilbertVectorLp Ω 2) (f : ScalarLp Ω 2),
              ⇑q =ᵐ[volumeOn (Ω \ A.coreUnion)] ⇑q' → Q (q, f) = Q (q', f)) ∧
            ∀ (q : HilbertVectorLp Ω 2) (f : ScalarLp Ω 2), SatisfiesCurrentEquation q f →
              (∃ R : ι → HilbertVectorLp Ω 2, Q (q, f) - q = ∑ i, R i ∧
                ∀ i, VanishesOff (volumeOn Ω) (closure (A.ball i)) ⇑(R i) ∧
                  ∀ v : H1Function (A.ball i),
                    (∫ x in A.ball i, vecDot ((R i x).toVec) (v.grad x)) = 0) ∧
              ∀ E : Set (Vec d), MeasurableSet E → E ⊆ Ω → A.ContainsMeetingBalls E →
                (eLpNorm ⇑(Q (q, f)) 2 (volumeOn E)).toReal ≤ C *
                  ((eLpNorm ⇑q 2 (volumeOn (E \ A.coreUnion))).toReal +
                    (eLpNorm (fun x => A.radiusWeight x * f x) 2 (volumeOn E)).toReal) := by
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨C, hC, hbound⟩ := SamplingFamily.exists_uniformL2Operators d hd₂ C₁
  refine ⟨C, hC, ?_⟩
  intro ι _ Ω hΩ A
  let S := fun i => (A.localL2Pair hd₂ hΩ.measurableSet i).1
  let V := fun i => (A.localL2Pair hd₂ hΩ.measurableSet i).2
  let G := SamplingFamily.gradientL2 S
  let B := SamplingFamily.valueL2 V
  have hS (i : ι) := (A.localL2Pair_spec hd₂ hΩ.measurableSet i).1
  have hV (i : ι) := (A.localL2Pair_spec hd₂ hΩ.measurableSet i).2
  have hG := A.gradientL2_apply_ae S hS
  have hB := A.valueL2_apply_ae V hV
  obtain ⟨N, hNB, hGn, hNn, hN⟩ := hbound hΩ.measurableSet A G B hG hB
  refine ⟨A.currentRepresentative hd₂ hΩ.measurableSet, ?_, ?_⟩
  · intro q q' f hq
    rw [SamplingFamily.currentRepresentative]
    exact A.current_eq_of_eq_off_cores B hG q q' f hq
  · intro q f hq
    rw [SamplingFamily.currentRepresentative]
    constructor
    · refine ⟨fun i => currentLinearMap (S i) (V i) (q, f), current_sub_eq_sum S V q f, ?_⟩
      intro i
      refine ⟨(A.localCurrent_vanishesOff i (hS i) (hV i) q f).mono
        (fun _ hx hout => hx fun h => hout (subset_closure h)), ?_⟩
      exact A.localCurrent_pairing_eq_zero (by omega) hΩ i (hS i) (hV i) q f hq
    · intro E hE hEΩ hball
      exact A.current_local_norm_le hG hB hNB hN hC.le hGn hNn q f hE hEΩ hball

end IsotropicDrift.Foundations.Flattening
