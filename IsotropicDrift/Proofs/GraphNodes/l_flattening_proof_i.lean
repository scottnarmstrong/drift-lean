/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.Sobolev
public import IsotropicDrift.Foundations.Flattening.RawOperators
import IsotropicDrift.Foundations.Flattening.SegmentIdentity

/-!
# Graph node `l.flattening#proof-i`

Section 8: as `Π = 1 - ∑ ω_α`, `v♭ - v = ∑ ω_α ((v)_{L_α} - v) = 𝓑∇v`, a sum of
`H¹` functions with compact support in `supp ζ_α`, and `∇v♭ = 𝒢∇v` by the product rule.

Here `𝓑` is `SamplingFamily.valueOperator`, `𝒢` is `SamplingFamily.gradientOperator`, and
`v♭` is `SamplingFamily.flat` (with `H¹` representative `SamplingFamily.flatH1`).
-/

public section

open Function MeasureTheory Set PDE
open scoped BigOperators

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.Foundations IsotropicDrift.Foundations.Flattening

variable {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} {C₁ : ℝ} [Fintype ι]

/-- `v♭ - v = ∑_α ω_α ((v)_{L_α} - v)`. -/
theorem graphNode_flat_sub_eq_sum (A : SamplingFamily d ι Ω C₁) (v : Vec d → ℝ) (x : Vec d) :
    A.flat v x - v x = ∑ i, A.weight i x * (integralAverage (A.ball i) v - v x) := by
  unfold SamplingFamily.flat
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h := A.pi_add_sum_weight x
  linear_combination v x * h

/-- **`v♭ - v = 𝓑∇v`** almost everywhere on `Ω`. -/
theorem graphNode_flat_sub_eq_valueOperator (hd : 0 < d) (A : SamplingFamily d ι Ω C₁)
    (v : H1Function Ω) :
    (fun x => A.flat v x - v x) =ᵐ[volumeOn Ω] A.valueOperator v.grad := by
  have hlocal (i : ι) : ∀ᵐ x ∂volumeOn Ω, x ∈ A.ball i →
      A.segmentOperator i v.grad x = integralAverage (A.ball i) v - v x := by
    have he := segmentPotential_ball_gradient hd (A.center i) (A.radius_pos i)
      (v.restrict (isOpen_euclideanBall _ _) (A.ball_subset i))
    change A.segmentOperator i v.grad =ᵐ[volumeOn (A.ball i)]
      (fun x => integralAverage (A.ball i) v - v x) at he
    have hL : MeasurableSet (A.ball i) := measurableSet_euclideanBall _ _
    have hm : (volumeOn Ω).restrict (A.ball i) = volumeOn (A.ball i) := by
      rw [volumeOn, Measure.restrict_restrict hL, inter_eq_left.mpr (A.ball_subset i)]
    exact (ae_restrict_iff' hL).mp (hm.symm ▸ he)
  filter_upwards [ae_all_iff.mpr hlocal] with x hx
  rw [graphNode_flat_sub_eq_sum, SamplingFamily.valueOperator]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x ∈ A.ball i
  · rw [hx i h]
  · have hw : A.weight i x = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
      h (A.support_subset i (A.weight_tsupport_subset i hs))
    rw [hw, zero_mul, zero_mul]

/-- `v♭ - v` is a finite sum of `H¹(Ω)` functions `ω_α ((v)_{L_α} - v)`, each vanishing outside
the compact set `supp ζ_α ⊆ L_α`. -/
theorem graphNode_flat_sub_sum_h1 (hΩ : IsOpen Ω) (A : SamplingFamily d ι Ω C₁)
    (v : H1Function Ω) :
    ∃ w : ι → H1Function Ω,
      (∀ i x, w i x = A.weight i x * (integralAverage (A.ball i) v - v x)) ∧
      (∀ i, IsCompact (tsupport (A.cutoff i)) ∧ tsupport (A.cutoff i) ⊆ A.ball i ∧
        ∀ x ∉ tsupport (A.cutoff i), w i x = 0) ∧
      ∀ x, A.flat v x - v x = ∑ i, w i x := by
  refine ⟨fun i => A.correction hΩ i (integralAverage (A.ball i) v) v,
    fun i x => A.correction_apply hΩ i _ v x, fun i => ?_, fun x => ?_⟩
  · refine ⟨A.compact_support i, A.support_subset i, fun x hx => ?_⟩
    have hw : A.weight i x = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
      hx (A.weight_tsupport_subset i hs)
    change (A.correction hΩ i (integralAverage (A.ball i) v) v).toFun x = 0
    rw [A.correction_apply, hw, zero_mul]
  · rw [graphNode_flat_sub_eq_sum]
    exact Finset.sum_congr rfl fun i _ => (A.correction_apply hΩ i _ v x).symm

/-- **`l.flattening#proof-i`** (Section 8): `v♭ - v ∈ H¹_0(Ω)`,
`v♭ - v = 𝓑∇v` and `∇v♭ = 𝒢∇v` almost everywhere on `Ω`. -/
theorem graphNode_l_flattening_proof_i (hd : 0 < d) (hΩ : IsOpen Ω)
    (A : SamplingFamily d ι Ω C₁) (v : H1Function Ω) :
    MemH10 Ω (fun x => A.flat v x - v x) ∧
      (fun x => A.flat v x - v x) =ᵐ[volumeOn Ω] A.valueOperator v.grad ∧
      (A.flatH1 hΩ v).grad =ᵐ[volumeOn Ω] A.gradientOperator v.grad :=
  ⟨A.flat_sub_memH10 hΩ v, graphNode_flat_sub_eq_valueOperator hd A v,
    (A.gradientOperator_eq_flatH1_grad hd hΩ v).symm⟩

end IsotropicDrift.GraphNodes

end
