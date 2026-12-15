/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.Sobolev
public import IsotropicDrift.Foundations.Flattening.SegmentBound
import IsotropicDrift.Foundations.Flattening.SegmentIdentity
import IsotropicDrift.Foundations.Flattening.MaximalDifferentiation

/-!
# Value and gradient operators of flattening

The ballwise segment integrals act on arbitrary fields. Their weighted
sums give the value correction and the gradient operator used in
Section 8.
-/

public section

open Filter Function MeasureTheory Set PDE PDE.Trudinger PDE.Ch4Infra
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.Flattening.SamplingFamily

open Bogovskii

variable {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} {C₁ : ℝ}
variable [Fintype ι] (A : SamplingFamily d ι Ω C₁)

/-- The segment integral from a point to points averaged on its sampling ball. -/
@[expose] noncomputable def segmentOperator (i : ι) (Y : Vec d → Vec d) : Vec d → ℝ :=
  segmentPotential (A.ball i) (A.ball i) Y

/-- The correction to the scalar function induced by a field. -/
@[expose] noncomputable def valueOperator (Y : Vec d → Vec d) (x : Vec d) : ℝ :=
  ∑ i, A.weight i x * A.segmentOperator i Y x

/-- The field operator that gives the gradient of scalar flattening. -/
@[expose] noncomputable def gradientOperator (Y : Vec d → Vec d) (x : Vec d) : Vec d :=
  A.pi x • Y x + ∑ i, A.segmentOperator i Y x • classicalGradient (A.weight i) x

/-- The maximal function of the Euclidean magnitude, extended by zero. -/
@[expose] noncomputable def fieldMaximal (U : Set (Vec d)) (Y : Vec d → Vec d)
    (x : Vec d) : ℝ≥0∞ :=
  centeredBallMaximal (U.indicator fun y => vecEuclideanNorm (Y y)) x

theorem ae_cutoff_differentiable :
    ∀ᵐ x ∂volume, ∀ i, DifferentiableAt ℝ (A.cutoff i) x :=
  ae_all_iff.mpr fun i =>
    ((A.cutoff_eucLip i).mono (le_max_right 0 (C₁ / A.radius i))).ae_differentiableAt
      (le_max_left _ _)

private theorem weight_grad_eq_zero_of_cutoff_fderiv_eq_zero {i : ι} {x : Vec d}
    (hx : DifferentiableAt ℝ (A.cutoff i) x) (hz : fderiv ℝ (A.cutoff i) x = 0) :
    classicalGradient (A.weight i) x = 0 := by
  ext j
  rw [classicalGradient_apply, A.weight_fderiv i x hx, hz, smul_zero]
  rfl

private theorem weight_grad_eq_zero_off_ball {i : ι} {x : Vec d}
    (hx : x ∉ A.ball i) : classicalGradient (A.weight i) x = 0 := by
  ext j
  rw [classicalGradient_apply,
    fderiv_of_notMem_tsupport ℝ (fun h => hx (A.support_subset i (A.weight_tsupport_subset i h)))]
  rfl

/-- The field operator ignores the input on the union of the cores. -/
theorem ae_gradientOperator_eq_zero_on_cores (Y : Vec d → Vec d) :
    ∀ᵐ x ∂volume, x ∈ A.coreUnion → A.gradientOperator Y x = 0 := by
  filter_upwards [A.ae_cutoff_differentiable] with x hd hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  rw [gradientOperator, A.pi_eq_zero_on_core hi, zero_smul, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  have hzero : classicalGradient (A.weight j) x = 0 := by
    ext k
    rw [classicalGradient_apply, A.weight_fderiv_eq_zero_on_core hi (hd j)]
    rfl
  rw [hzero, smul_zero]

/-- The gradient formula agrees a.e. with the weak Sobolev gradient. -/
theorem gradientOperator_eq_flatH1_grad (hd : 0 < d) (hΩ : IsOpen Ω) (v : H1Function Ω) :
    A.gradientOperator v.grad =ᵐ[volumeOn Ω] (A.flatH1 hΩ v).grad := by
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
  rw [gradientOperator, A.flatH1_grad]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x ∈ A.ball i
  · rw [hx i h]
  · rw [A.weight_grad_eq_zero_off_ball h, smul_zero, smul_zero]

private theorem euclideanNorm_weight_grad_le (hd : 0 < d) (i : ι) {x : Vec d}
    (hx : DifferentiableAt ℝ (A.cutoff i) x) :
    vecEuclideanNorm (classicalGradient (A.weight i) x) ≤ C₁ / A.radius i := by
  let p := ∏ j with A.generation i < A.generation j, (1 - A.cutoff j x)
  have h0 : 0 ≤ p := Finset.prod_nonneg fun j _ => sub_nonneg.mpr (A.cutoff_le_one j x)
  have h1 : p ≤ 1 := Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (A.cutoff_le_one j x))
    (fun j _ => sub_le_self _ (A.cutoff_nonneg j x))
  have he : classicalGradient (A.weight i) x = p • classicalGradient (A.cutoff i) x := by
    ext j
    rw [classicalGradient_apply, A.weight_fderiv i x hx]
    rfl
  rw [he, vecEuclideanNorm_smul, abs_of_nonneg h0]
  refine (mul_le_mul_of_nonneg_right h1 (vecEuclideanNorm_nonneg _)).trans ?_
  rw [one_mul]
  exact (A.cutoff_eucLip i).vecEuclideanNorm_classicalGradient_le
    ((A.cutoff_eucLip i).nonneg hd) hx

private theorem fieldMaximal_mono {U V : Set (Vec d)} (hUV : U ⊆ V)
    (Y : Vec d → Vec d) (x : Vec d) : fieldMaximal U Y x ≤ fieldMaximal V Y x := by
  apply centeredBallMaximal_mono_ae _ x
  apply ae_of_all
  intro y
  by_cases hy : y ∈ U
  · rw [indicator_of_mem hy, indicator_of_mem (hUV hy)]
  · simp only [indicator_of_notMem hy, abs_zero, abs_nonneg]

private theorem ae_field_enorm_le_fieldMaximal (hΩ : MeasurableSet Ω) (Y : Vec d → Vec d)
    (hY : MemLp (fun x => vecEuclideanNorm (Y x)) 2 (volumeOn Ω)) :
    ∀ᵐ x ∂volumeOn Ω, ENNReal.ofReal (vecEuclideanNorm (Y x)) ≤ fieldMaximal Ω Y x := by
  have hg : MemLp (Ω.indicator fun x => vecEuclideanNorm (Y x)) 2 volume :=
    (memLp_indicator_iff_restrict hΩ).mpr hY
  filter_upwards [ae_restrict_of_ae (ae_enorm_le_centeredBallMaximal hg), ae_restrict_mem hΩ] with x hx hxΩ
  rw [indicator_of_mem hxΩ, Real.enorm_eq_ofReal (vecEuclideanNorm_nonneg _)] at hx
  exact hx

private theorem scalar_weight_mul_bound {a b : ℝ} (ha : 0 ≤ a)
    {M : ℝ≥0∞} {Q : ℝ≥0∞} (hQ : Q ≤ ENNReal.ofReal b * M) :
    ENNReal.ofReal a * Q ≤ ENNReal.ofReal (a * b) * M := by
  rw [ENNReal.ofReal_mul ha]
  exact (mul_le_mul_right hQ _).trans_eq (mul_assoc ..).symm

private theorem radiusWeight_nonneg (x : Vec d) : 0 ≤ A.radiusWeight x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (A.radius_pos i).le (A.weight_nonneg i x)

/-- Both operators have maximal bounds with constants independent of
the number of sampling balls and generations. -/
theorem exists_operator_maximal_bounds (d : ℕ) (hd : 2 ≤ d) (C₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] {Ω : Set (Vec d)}, MeasurableSet Ω →
        ∀ (A : SamplingFamily d ι Ω C₁) (Y : Vec d → Vec d),
        AEMeasurable Y (volumeOn Ω) →
        MemLp (fun x => vecEuclideanNorm (Y x)) 2 (volumeOn Ω) →
        ∀ᵐ x ∂volumeOn Ω,
          ENNReal.ofReal (vecEuclideanNorm (A.gradientOperator Y x)) ≤
            ENNReal.ofReal C * fieldMaximal Ω Y x ∧
          ‖A.valueOperator Y x‖ₑ ≤
            ENNReal.ofReal (C * A.radiusWeight x) * fieldMaximal Ω Y x := by
  classical
  obtain ⟨K, hK, hsegment⟩ := exists_segmentPotential_ball_bound d hd
  let P := max 0 C₁
  refine ⟨1 + P * K + K, by dsimp [P]; positivity, ?_⟩
  intro ι _ Ω hΩ A Y hm hY
  filter_upwards [ae_restrict_of_ae A.ae_cutoff_differentiable, ae_field_enorm_le_fieldMaximal hΩ Y hY]
    with x hdif hfield
  let M := fieldMaximal Ω Y x
  have hseg (i : ι) (hx : x ∈ A.ball i) :
      ‖A.segmentOperator i Y x‖ₑ ≤ ENNReal.ofReal (K * A.radius i) * M := by
    have hmi := hm.mono_ac (Measure.restrict_mono_set volume (A.ball_subset i)).absolutelyContinuous
    exact (hsegment (A.center i) (A.radius_pos i) hmi x hx).trans
      (mul_le_mul_right (fieldMaximal_mono (A.ball_subset i) Y x) _)
  have hp : 0 ≤ P := le_max_left _ _
  have hgterm (i : ι) :
      ENNReal.ofReal (vecEuclideanNorm
        (A.segmentOperator i Y x • classicalGradient (A.weight i) x)) ≤
          ENNReal.ofReal (P * K) * M := by
    by_cases hx : x ∈ A.ball i
    · have hh := A.euclideanNorm_weight_grad_le (by omega) i (hdif i)
      have hh' := hh.trans (div_le_div_of_nonneg_right (le_max_right 0 C₁) (A.radius_pos i).le)
      rw [vecEuclideanNorm_smul, ENNReal.ofReal_mul (abs_nonneg _),
        ← Real.enorm_eq_ofReal_abs]
      calc
        _ ≤ ENNReal.ofReal (P / A.radius i) * ‖A.segmentOperator i Y x‖ₑ := by
          rw [mul_comm]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hh') _
        _ ≤ ENNReal.ofReal (P / A.radius i * (K * A.radius i)) * M :=
          scalar_weight_mul_bound (div_nonneg hp (A.radius_pos i).le) (hseg i hx)
        _ = _ := by
          congr 2
          field_simp [(A.radius_pos i).ne']
    · simp only [A.weight_grad_eq_zero_off_ball hx, smul_zero, vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec d) = 0), ENNReal.ofReal_zero,
        zero_le]
  have hsum :
      ENNReal.ofReal (vecEuclideanNorm (∑ i, A.segmentOperator i Y x •
        classicalGradient (A.weight i) x)) ≤ ENNReal.ofReal (P * K) * M := by
    by_cases hex : ∃ i, fderiv ℝ (A.cutoff i) x ≠ 0
    · obtain ⟨i, hi⟩ := hex
      rw [Finset.sum_eq_single i]
      · exact hgterm i
      · intro j _ hji
        have hz : fderiv ℝ (A.cutoff j) x = 0 :=
          not_not.mp fun hj => hji (A.eq_of_cutoff_fderiv_ne_zero hj hi)
        rw [A.weight_grad_eq_zero_of_cutoff_fderiv_eq_zero (hdif j) hz, smul_zero]
      · exact fun hi => (hi (Finset.mem_univ i)).elim
    · rw [Finset.sum_eq_zero]
      · simp only [vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec d) = 0), ENNReal.ofReal_zero, zero_le]
      · intro i _
        have hz : fderiv ℝ (A.cutoff i) x = 0 := not_not.mp fun hi => hex ⟨i, hi⟩
        rw [A.weight_grad_eq_zero_of_cutoff_fderiv_eq_zero (hdif i) hz, smul_zero]
  have hpi : ENNReal.ofReal (vecEuclideanNorm (A.pi x • Y x)) ≤ M := by
    rw [vecEuclideanNorm_smul, abs_of_nonneg (A.pi_nonneg x)]
    exact (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (A.pi_le_one x) (vecEuclideanNorm_nonneg _)).trans_eq
        (one_mul _))).trans hfield
  constructor
  · rw [gradientOperator]
    refine (ENNReal.ofReal_le_ofReal (vecEuclideanNorm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _)]
    refine (add_le_add hpi hsum).trans ?_
    nth_rw 1 [← one_mul M]
    rw [← add_mul, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg hp hK.le)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hK.le)) _
  · have hterm (i : ι) : ‖A.weight i x * A.segmentOperator i Y x‖ₑ ≤
        ENNReal.ofReal (K * (A.radius i * A.weight i x)) * M := by
      by_cases hx : x ∈ A.ball i
      · rw [enorm_mul, Real.enorm_eq_ofReal (A.weight_nonneg i x)]
        refine (scalar_weight_mul_bound (A.weight_nonneg i x) (hseg i hx)).trans_eq ?_
        congr 2
        ring
      · simp only [A.weight_eq_zero_of_cutoff_eq_zero (A.cutoff_eq_zero_of_not_mem_ball hx),
          zero_mul, enorm_zero, zero_le]
    rw [valueOperator]
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      mul_nonneg hK.le (mul_nonneg (A.radius_pos i).le (A.weight_nonneg i x))),
      ← Finset.mul_sum]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (add_nonneg zero_le_one (mul_nonneg hp hK.le))) (A.radiusWeight_nonneg x))) _


end IsotropicDrift.Foundations.Flattening.SamplingFamily
