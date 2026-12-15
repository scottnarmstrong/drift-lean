/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.Multipliers

/-!
# Assembly of the flattening operators

The bounded operators on the ambient L² spaces realize the exact
representative formulas of the value and gradient corrections.
-/

public section

open Filter Function MeasureTheory Set PDE PDE.Ch4Infra
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.Flattening

variable {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} {C₁ : ℝ}
variable [Fintype ι]

namespace SamplingFamily

variable (A : SamplingFamily d ι Ω C₁)

/-- The value correction contributed by a single sampling ball. -/
@[expose] noncomputable def localValue (i : ι) (Y : Vec d → Vec d) (x : Vec d) : ℝ :=
  A.weight i x * A.segmentOperator i Y x

/-- The gradient correction contributed by a single sampling ball. -/
@[expose] noncomputable def localGradient (i : ι) (Y : Vec d → Vec d) (x : Vec d) : Vec d :=
  A.segmentOperator i Y x • classicalGradient (A.weight i) x - A.weight i x • Y x

private theorem weight_abs_eq_zero_off_ball (i : ι) {x : Vec d} (hx : x ∉ A.ball i) :
    A.weight i x = 0 :=
  A.weight_eq_zero_of_cutoff_eq_zero (A.cutoff_eq_zero_of_not_mem_ball hx)

private theorem weight_gradient_eq_zero_off_ball (i : ι) {x : Vec d} (hx : x ∉ A.ball i) :
    classicalGradient (A.weight i) x = 0 := by
  ext j
  rw [classicalGradient_apply,
    fderiv_of_notMem_tsupport ℝ (fun h => hx (A.support_subset i (A.weight_tsupport_subset i h)))]
  rfl

private theorem weight_continuous (i : ι) : Continuous (A.weight i) := by
  obtain ⟨L, hL, h⟩ := A.weight_eucLip i
  exact h.continuous hL

/-- The weighted sum of radii is a bounded continuous multiplier. -/
theorem radiusWeight_continuous : Continuous A.radiusWeight :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (A.weight_continuous i)

theorem abs_radiusWeight_le (x : Vec d) : |A.radiusWeight x| ≤ ∑ i, A.radius i := by
  unfold radiusWeight
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (A.radius_pos i).le (A.weight_nonneg i x))]
  apply Finset.sum_le_sum
  intro i _
  have hw := A.weight_abs_le_one i x
  rw [abs_of_nonneg (A.weight_nonneg i x)] at hw
  exact (mul_le_mul_of_nonneg_left hw (A.radius_pos i).le).trans_eq (mul_one _)

private theorem grad_weight_mem (i : ι) :
    ∃ L : ℝ, AEStronglyMeasurable (toHilbertVecField (classicalGradient (A.weight i))) (volumeOn Ω) ∧
      ∀ᵐ x ∂volumeOn Ω, ‖toHilbertVecField (classicalGradient (A.weight i)) x‖ ≤ L := by
  obtain ⟨L, hL, hLip⟩ := A.weight_eucLip i
  refine ⟨L, ?_, ?_⟩
  · apply Internal.toHilbert.continuous.comp_aestronglyMeasurable
    apply AEMeasurable.aestronglyMeasurable
    apply AEMeasurable.of_eval
    intro j
    exact ((EucLip.aestronglyMeasurable_partialDeriv j).mono_measure Measure.restrict_le_self).aemeasurable
  · filter_upwards [ae_restrict_of_ae (hLip.ae_differentiableAt hL)] with x hx
    rw [toHilbertVecField, HilbertVec.norm_eq_vecEuclideanNorm, HilbertVec.toVec_toHilbertVec]
    exact hLip.vecEuclideanNorm_classicalGradient_le hL hx

/-- The ambient L² operators contributed by one sampling ball. -/
theorem exists_localL2Operators (hd : 2 ≤ d) (hΩ : MeasurableSet Ω) (i : ι) :
    ∃ (S : HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2)
      (B : HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2),
      (∀ Y, ⇑(S Y) =ᵐ[volumeOn Ω] toHilbertVecField (A.localGradient i fun x => (Y x).toVec)) ∧
      (∀ Y, ⇑(B Y) =ᵐ[volumeOn Ω] A.localValue i fun x => (Y x).toVec) := by
  obtain ⟨D, hD⟩ := exists_segmentL2Operator hd hΩ (A.center i) (A.radius_pos i) (A.ball_subset i)
  have hweight : AEStronglyMeasurable (A.weight i) (volumeOn Ω) :=
    (A.weight_continuous i).aestronglyMeasurable
  have hwb := ae_of_all (volumeOn Ω) (A.weight_abs_le_one i)
  obtain ⟨W, hW⟩ := exists_scaleL2 (E := HilbertVec d) (A.weight i) hweight 1 hwb
  obtain ⟨V, hV⟩ := exists_scaleL2 (E := ℝ) (A.weight i) hweight 1 hwb
  obtain ⟨L, hgm, hgb⟩ := A.grad_weight_mem i
  obtain ⟨P, hP⟩ := exists_scaleToFieldL2 _ hgm L hgb
  refine ⟨P.comp D - W, V.comp D, ?_, ?_⟩
  · intro Y
    filter_upwards [hP (D Y), hD Y, hW Y, Lp.coeFn_sub (P (D Y)) (W Y)] with x hp hd' hw hs
    change (D Y) x = (A.ball i).indicator (A.segmentOperator i (fun y => (Y y).toVec)) x at hd'
    change ((P (D Y) - W Y) x) = (A.localGradient i (fun y => (Y y).toVec) x).toHilbertVec
    rw [hs, Pi.sub_apply, hp, hd', hw, localGradient]
    change _ = Internal.toHilbert (_ - _)
    rw [map_sub, map_smul, map_smul, Internal.toHilbert_apply,
      Internal.toHilbert_apply, Vec.toHilbertVec_toVec]
    by_cases hx : x ∈ A.ball i
    · rw [indicator_of_mem hx, toHilbertVecField]
    · rw [indicator_of_notMem hx, toHilbertVecField, A.weight_gradient_eq_zero_off_ball i hx]
      change _ = _ • Internal.toHilbert (0 : Vec d) - _
      rw [map_zero, smul_zero, zero_smul]
  · intro Y
    filter_upwards [hV (D Y), hD Y] with x hv hd'
    change (D Y) x = (A.ball i).indicator (A.segmentOperator i (fun y => (Y y).toVec)) x at hd'
    change (V (D Y)) x = A.localValue i (fun y => (Y y).toVec) x
    rw [hv, hd', localValue, smul_eq_mul]
    by_cases hx : x ∈ A.ball i
    · rw [indicator_of_mem hx]
    · simp only [A.weight_abs_eq_zero_off_ball i hx, zero_mul]

/-- Sum of the local gradient corrections and the identity, in representative form. -/
theorem add_sum_localGradient (Y : Vec d → Vec d) (x : Vec d) :
    Y x + ∑ i, A.localGradient i Y x = A.gradientOperator Y x := by
  simp only [localGradient, gradientOperator, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have he : A.pi x = 1 - ∑ i, A.weight i x := eq_sub_of_add_eq (A.pi_add_sum_weight x)
  rw [he, sub_smul, one_smul]
  abel

/-- A single local contribution depends only on the input on its ball. -/
theorem localOperators_eq_zero_of_input_eq_zero (i : ι) (Y : Vec d → Vec d)
    (hY : Y =ᵐ[volumeOn (A.ball i)] 0) :
    ∀ᵐ x ∂volumeOn Ω, A.localGradient i Y x = 0 ∧ A.localValue i Y x = 0 := by
  have hL : MeasurableSet (A.ball i) := measurableSet_euclideanBall (A.center i) (A.radius i)
  have hD : A.segmentOperator i Y = 0 := by
    rw [segmentOperator, Bogovskii.segmentPotential_congr_ae hL hY]
    simpa only [zero_smul] using Bogovskii.segmentPotential_smul (A.ball i) (A.ball i) 0 Y
  have he : (volumeOn Ω).restrict (A.ball i) = volumeOn (A.ball i) :=
    Measure.restrict_restrict_of_subset (A.ball_subset i)
  filter_upwards [(ae_restrict_iff' hL).mp (he.symm ▸ hY)] with x hx
  by_cases h : x ∈ A.ball i
  · simp only [localGradient, localValue, hD, Pi.zero_apply, hx h, zero_smul, smul_zero, sub_zero, mul_zero,
      and_self]
  · simp only [localGradient, localValue, A.weight_abs_eq_zero_off_ball i h,
      A.weight_gradient_eq_zero_off_ball i h, smul_zero, zero_smul, sub_zero, zero_mul, and_self]

/-- A local contribution vanishes outside its ball for every input. -/
theorem localOperators_eq_zero_off_ball (i : ι) (Y : Vec d → Vec d) {x : Vec d}
    (hx : x ∉ A.ball i) :
    A.localGradient i Y x = 0 ∧ A.localValue i Y x = 0 := by
  simp only [localGradient, localValue, A.weight_abs_eq_zero_off_ball i hx,
    A.weight_gradient_eq_zero_off_ball i hx, smul_zero, zero_smul, sub_zero, zero_mul, and_self]

/-- The sum of the value correction operators. -/
@[expose] noncomputable def valueL2
    (B : ι → HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2) :
    HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2 := ∑ i, B i

/-- The identity plus the sum of the gradient correction operators. -/
@[expose] noncomputable def gradientL2
    (S : ι → HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2) :
    HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2 := ContinuousLinearMap.id ℝ _ + ∑ i, S i

theorem valueL2_apply_ae
    (B : ι → HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2)
    (hB : ∀ i Y, ⇑(B i Y) =ᵐ[volumeOn Ω] A.localValue i fun x => (Y x).toVec)
    (Y : HilbertVectorLp Ω 2) :
    ⇑(valueL2 B Y) =ᵐ[volumeOn Ω] A.valueOperator fun x => (Y x).toVec := by
  simp only [valueL2, sum_apply]
  exact (Lp.coeFn_finsetSum _ _).trans
    ((ae_all_iff.mpr fun i => hB i Y).mono fun x hx => by
      simp only [Finset.sum_apply, valueOperator, localValue, hx])

theorem gradientL2_apply_ae
    (S : ι → HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2)
    (hS : ∀ i Y, ⇑(S i Y) =ᵐ[volumeOn Ω] toHilbertVecField (A.localGradient i fun x => (Y x).toVec))
    (Y : HilbertVectorLp Ω 2) :
    ⇑(gradientL2 S Y) =ᵐ[volumeOn Ω] toHilbertVecField (A.gradientOperator fun x => (Y x).toVec) := by
  simp only [gradientL2, add_apply, ContinuousLinearMap.id_apply,
    sum_apply]
  filter_upwards [Lp.coeFn_add Y (∑ i, S i Y), Lp.coeFn_finsetSum Finset.univ (fun i => S i Y),
    ae_all_iff.mpr fun i => hS i Y] with x hx ha hh
  rw [hx, Pi.add_apply, ha, Finset.sum_apply]
  simp only [hh, toHilbertVecField]
  change Y x + ∑ i, Internal.toHilbert (A.localGradient i (fun y => (Y y).toVec) x) =
    Internal.toHilbert (A.gradientOperator (fun y => (Y y).toVec) x)
  rw [← map_sum, ← A.add_sum_localGradient, map_add]
  exact congrArg (· + _) (Internal.toHilbert.apply_symm_apply (Y x)).symm

end SamplingFamily

end IsotropicDrift.Foundations.Flattening
