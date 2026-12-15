/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.OperatorSupport
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The linear current obtained by Hilbert adjoints

This realizes the Riesz representative of the functional in
Section 8. The same pairing identifies the
single-ball terms and their support.
-/

public section

open Filter MeasureTheory Set PDE InnerProductSpace
open scoped BigOperators

namespace IsotropicDrift.Foundations.Flattening

variable {d : ℕ} {Ω : Set (Vec d)}

/-- Adjoint formula for the current associated with a gradient and a value operator. -/
@[expose] noncomputable def currentLinearMap
    (G : HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2)
    (B : HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2) :
    HilbertVectorLp Ω 2 × ScalarLp Ω 2 →ₗ[ℝ] HilbertVectorLp Ω 2 :=
  G.adjoint.toLinearMap.comp (LinearMap.fst ℝ _ _) -
    B.adjoint.toLinearMap.comp (LinearMap.snd ℝ _ _)

/-- The pairing of the current is its defining functional. -/
theorem currentLinearMap_pairing
    (G : HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2)
    (B : HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2)
    (q : HilbertVectorLp Ω 2) (f : ScalarLp Ω 2) (Y : HilbertVectorLp Ω 2) :
    inner ℝ (currentLinearMap G B (q, f)) Y = inner ℝ q (G Y) - inner ℝ f (B Y) := by
  change inner ℝ (G.adjoint q - B.adjoint f) Y = _
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

/-- The adjoint formula is the unique representative of its functional. -/
theorem currentLinearMap_characterization
    (G : HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2)
    (B : HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2)
    (q : HilbertVectorLp Ω 2) (f : ScalarLp Ω 2) (J : HilbertVectorLp Ω 2) :
    J = currentLinearMap G B (q, f) ↔
      ∀ Y, inner ℝ J Y = inner ℝ q (G Y) - inner ℝ f (B Y) := by
  constructor
  · rintro rfl Y
    exact currentLinearMap_pairing G B q f Y
  · intro h
    exact ext_inner_right ℝ fun Y => (h Y).trans (currentLinearMap_pairing G B q f Y).symm

/-- The total current correction is the sum of the single-ball adjoint terms. -/
theorem current_sub_eq_sum {ι : Type*} [Fintype ι]
    (S : ι → HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2)
    (B : ι → HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2)
    (q : HilbertVectorLp Ω 2) (f : ScalarLp Ω 2) :
    currentLinearMap (SamplingFamily.gradientL2 S) (SamplingFamily.valueL2 B) (q, f) - q =
      ∑ i, currentLinearMap (S i) (B i) (q, f) := by
  apply ext_inner_right ℝ
  intro Y
  simp only [inner_sub_left, currentLinearMap_pairing, sum_inner, SamplingFamily.gradientL2,
    SamplingFamily.valueL2, add_apply, ContinuousLinearMap.id_apply, sum_apply,
    inner_add_right, inner_sum, Finset.sum_sub_distrib]
  ring

namespace SamplingFamily

variable {ι : Type*} [Fintype ι] {C₁ : ℝ} (A : SamplingFamily d ι Ω C₁)

private theorem localL2_eq_zero_of_input_eq_zero (i : ι)
    {S : HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2}
    {B : HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2}
    (hS : ∀ Y, ⇑(S Y) =ᵐ[volumeOn Ω] toHilbertVecField (A.localGradient i fun x => (Y x).toVec))
    (hB : ∀ Y, ⇑(B Y) =ᵐ[volumeOn Ω] A.localValue i fun x => (Y x).toVec)
    {Y : HilbertVectorLp Ω 2} (hY : (fun x => (Y x).toVec) =ᵐ[volumeOn (A.ball i)] 0) :
    S Y = 0 ∧ B Y = 0 := by
  have hlocal := A.localOperators_eq_zero_of_input_eq_zero i _ hY
  constructor
  · apply Lp.ext
    filter_upwards [hlocal, hS Y, Lp.coeFn_zero (E := HilbertVec d) (p := 2) (μ := volumeOn Ω)]
      with x h hs hz
    rw [hz, hs, toHilbertVecField, h.1, ← Internal.toHilbert_apply, map_zero, Pi.zero_apply]
  · apply Lp.ext
    filter_upwards [hlocal, hB Y, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volumeOn Ω)] with x h hb hz
    rw [hz, hb, h.2, Pi.zero_apply]

/-- Each adjoint remainder vanishes off its sampling ball. -/
theorem localCurrent_vanishesOff (i : ι)
    {S : HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2}
    {B : HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2}
    (hS : ∀ Y, ⇑(S Y) =ᵐ[volumeOn Ω] toHilbertVecField (A.localGradient i fun x => (Y x).toVec))
    (hB : ∀ Y, ⇑(B Y) =ᵐ[volumeOn Ω] A.localValue i fun x => (Y x).toVec)
    (q : HilbertVectorLp Ω 2) (f : ScalarLp Ω 2) :
    VanishesOff (volumeOn Ω) (A.ball i) ⇑(currentLinearMap S B (q, f)) := by
  let Q := currentLinearMap S B (q, f)
  have hL : MeasurableSet (A.ball i) := measurableSet_euclideanBall _ _
  obtain ⟨I, hI⟩ := exists_indicatorL2 (μ := volumeOn Ω) (HilbertVec d) hL.compl
  have hzero : I Q = 0 := by
    apply ext_inner_right ℝ
    intro Y
    have hy : (fun x => ((I Y) x).toVec) =ᵐ[volumeOn (A.ball i)] 0 := by
      filter_upwards [ae_mono (Measure.restrict_mono_set volume (A.ball_subset i)) (hI Y),
        ae_restrict_mem hL] with x hx hxL
      rw [hx, indicator_of_notMem (show x ∉ (A.ball i)ᶜ from not_not_intro hxL)]
      rfl
    obtain ⟨hs, hb⟩ := A.localL2_eq_zero_of_input_eq_zero i hS hB hy
    rw [inner_indicatorL2 (hI Q) (hI Y), currentLinearMap_pairing, hs, hb,
      inner_zero_right, inner_zero_right, sub_self, inner_zero_left]
  filter_upwards [hI Q, Lp.coeFn_zero (E := HilbertVec d) (p := 2) (μ := volumeOn Ω)]
    with x hx hz hxL
  have he : (I Q) x = Q x := hx.trans (indicator_of_mem hxL _)
  simpa only [hzero, hz, Pi.zero_apply] using he.symm

/-- The current uses only the restriction of the input current outside the cores. -/
theorem current_eq_of_eq_off_cores
    {G : HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2}
    (B : HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2)
    (hG : ∀ Y, ⇑(G Y) =ᵐ[volumeOn Ω] toHilbertVecField (A.gradientOperator fun x => (Y x).toVec))
    (q q' : HilbertVectorLp Ω 2) (f : ScalarLp Ω 2)
    (hq : ⇑q =ᵐ[volumeOn (Ω \ A.coreUnion)] ⇑q') :
    currentLinearMap G B (q, f) = currentLinearMap G B (q', f) := by
  apply ext_inner_right ℝ
  intro Y
  rw [currentLinearMap_pairing, currentLinearMap_pairing]
  congr 1
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have he : (volumeOn Ω).restrict A.coreUnionᶜ = volumeOn (Ω \ A.coreUnion) := by
    rw [volumeOn, Measure.restrict_restrict A.coreUnion_measurable.compl, inter_comm]
    rfl
  filter_upwards [(ae_restrict_iff' A.coreUnion_measurable.compl).mp (he.symm ▸ hq),
    hG Y, ae_restrict_of_ae (A.ae_gradientOperator_eq_zero_on_cores fun x => (Y x).toVec)]
    with x hq' hg hz
  by_cases hK : x ∈ A.coreUnion
  · rw [hg, toHilbertVecField, hz hK, ← Internal.toHilbert_apply, map_zero,
      inner_zero_right, inner_zero_right]
  · rw [hq' hK]

end SamplingFamily

end IsotropicDrift.Foundations.Flattening
