/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.Sobolev
import IsotropicDrift.Foundations.Flattening.Scalar
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import PDEFoundation.PDE.Ch4.CaccioppoliEnergy
import PDEFoundation.Measure.BallVolume
import PDEFoundation.Sobolev.H1.Mean
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace

/-! # Flattening a bounded Lipschitz function -/

public section

open PDE PDE.Ch4Infra PDE.Trudinger Filter MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Flattening.SamplingFamily

open GoodLambda (norm_sub_triangle)

variable {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} {C₁ : ℝ} [Fintype ι]
variable (A : SamplingFamily d ι Ω C₁)

omit [Fintype ι] in
private theorem abs_average_sub_le (i : ι) {v : Vec d → ℝ} (hv : Continuous v)
    {c M : ℝ} (hM : ∀ z ∈ A.ball i, |v z - c| ≤ M) :
    |integralAverage (A.ball i) v - c| ≤ M := by
  let B := A.ball i
  have hb : 0 < (volume B).toReal := volume_euclideanBall_toReal_pos _ (A.radius_pos i)
  have hc : IsCompact (closure B) := by
    exact (isCompact_euclideanClosedBall (A.center i) (A.radius_pos i).le).of_isClosed_subset
      isClosed_closure (closure_minimal (euclideanBall_subset_euclideanClosedBall _ _)
        (isClosed_euclideanClosedBall _ _))
  have hm : MeasurableSet B := measurableSet_euclideanBall _ _
  have hvI : IntegrableOn v B := (hv.continuousOn.integrableOn_compact hc).mono_set subset_closure
  have hcI : IntegrableOn (fun _ : Vec d => c) B :=
    integrableOn_const (ne_top_of_le_ne_top
      (volume_euclideanBall_ne_top (A.center i) (A.radius_pos i).le) le_rfl)
  have hMI : IntegrableOn (fun _ : Vec d => M) B :=
    integrableOn_const (volume_euclideanBall_ne_top (A.center i) (A.radius_pos i).le)
  have eq : integralAverage B v - c = (volume B).toReal⁻¹ * ∫ z in B, (v z - c) := by
    rw [integralAverage, integral_sub hvI hcI, setIntegral_const, smul_eq_mul, measureReal_def,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  rw [eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hb.le)]
  calc
    _ ≤ (volume B).toReal⁻¹ * ∫ z in B, |v z - c| :=
      mul_le_mul_of_nonneg_left (by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict B) (fun z => v z - c)))
        (inv_nonneg.mpr hb.le)
    _ ≤ (volume B).toReal⁻¹ * ∫ _ in B, M :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_on (hvI.sub hcI).abs hMI hm hM)
        (inv_nonneg.mpr hb.le)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]

private theorem weighted_sub_eq {v : Vec d → ℝ} (y : Vec d) (c : ℝ) :
    A.flat v y - c = A.pi y * (v y - c) +
      ∑ i, A.weight i y * (integralAverage (A.ball i) v - c) := by
  simp only [flat, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h := A.pi_add_sum_weight y
  linear_combination c * h

/-- A pointwise bound on a continuous scalar function passes to its
flattening by the convex combination. -/
theorem abs_flat_sub_le {v : Vec d → ℝ} (hv : Continuous v) {c M : ℝ}
    (hM : ∀ y, |v y - c| ≤ M) (y : Vec d) :
    |A.flat v y - c| ≤ M := by
  rw [A.weighted_sub_eq y c]
  refine (abs_add_le _ _).trans ?_
  have hI : (∑ i, |A.weight i y * (integralAverage (A.ball i) v - c)|) ≤
      ∑ i, A.weight i y * M := by
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_of_nonneg (A.weight_nonneg i y)]
    exact mul_le_mul_of_nonneg_left (A.abs_average_sub_le i hv (fun z _ => hM z)) (A.weight_nonneg i y)
  calc
    _ ≤ A.pi y * M + ∑ i, A.weight i y * M := by
      rw [abs_mul, abs_of_nonneg (A.pi_nonneg y)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hM y) (A.pi_nonneg y))
        ((Finset.abs_sum_le_sum_abs _ _).trans hI)
    _ = _ := by rw [← Finset.sum_mul, ← add_mul, A.pi_add_sum_weight, one_mul]

/-- On each sampling ball, the mean differs from the original point
value by at most the Lipschitz constant times the sampling diameter. -/
theorem abs_flat_sub_self_le {v : Vec d → ℝ} {L R : ℝ}
    (hv : EucLip L v) (hL : 0 ≤ L) (hR : ∀ i, A.radius i ≤ R) (y : Vec d) :
    |A.flat v y - v y| ≤ (⋃ i, A.ball i).indicator (fun _ => 2 * R * L) y := by
  classical
  by_cases hy : y ∈ ⋃ i, A.ball i
  · rw [indicator_of_mem hy, A.weighted_sub_eq y (v y), sub_self, mul_zero, zero_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hR₀ : 0 ≤ R := by
      obtain ⟨i, _⟩ := mem_iUnion.mp hy
      exact (A.radius_pos i).le.trans (hR i)
    have hS : ∀ i, |A.weight i y * (integralAverage (A.ball i) v - v y)| ≤
        A.weight i y * (2 * R * L) := by
      intro i
      by_cases hi : y ∈ A.ball i
      · rw [abs_mul, abs_of_nonneg (A.weight_nonneg i y)]
        refine mul_le_mul_of_nonneg_left (A.abs_average_sub_le i (hv.continuous hL) ?_)
          (A.weight_nonneg i y)
        intro z hz
        have h1 := (mem_euclideanBall_iff_vecEuclideanNorm_lt (A.radius_pos i)).mp hz
        have h2 := (mem_euclideanBall_iff_vecEuclideanNorm_lt (A.radius_pos i)).mp hi
        have h3 := norm_sub_triangle z (A.center i) y
        rw [vecEuclideanNorm_sub_comm (A.center i) y] at h3
        exact (hv z y).trans (by
          rw [mul_comm (2 * R) L]
          exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3, hR i]) hL)
      · rw [A.weight_eq_zero_of_cutoff_eq_zero (A.cutoff_eq_zero_of_not_mem_ball hi),
          zero_mul, zero_mul, abs_zero]
    refine (Finset.sum_le_sum fun i _ => hS i).trans ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith only [A.pi_add_sum_weight y, A.pi_nonneg y])
      (mul_nonneg (by positivity) hL)).trans_eq (one_mul _)
  · rw [indicator_of_notMem hy, A.flat_eq_of_cutoffs_eq_zero, sub_self, abs_zero]
    exact fun i => A.cutoff_eq_zero_of_not_mem_ball fun hi => hy (mem_iUnion.mpr ⟨i, hi⟩)

omit [Fintype ι] in
private theorem eucLip_finsetSum (I : Finset ι) (f : ι → Vec d → ℝ) (L : ι → ℝ)
    (h : ∀ i ∈ I, EucLip (L i) (f i)) :
    EucLip (∑ i ∈ I, L i) (fun y => ∑ i ∈ I, f i y) := by
  intro x y
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => h i hi x y)

/-- Every fixed finite flattening preserves qualitative Lipschitz
regularity of bounded Lipschitz functions. -/
theorem flat_eucLip {v : Vec d → ℝ} {L M : ℝ} (hv : EucLip L v) (hL : 0 ≤ L)
    (hM : ∀ y, |v y| ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ EucLip B (A.flat v) := by
  classical
  choose Lw hLw hw using A.weight_eucLip
  have hπ : EucLip (∑ i, Lw i) A.pi := by
    have hh := (EucLip.const (1 : ℝ)).sub (eucLip_finsetSum Finset.univ A.weight Lw (fun i _ => hw i))
    have he : A.pi = fun y => 1 - ∑ i, A.weight i y :=
      funext fun y => eq_sub_of_add_eq (A.pi_add_sum_weight y)
    simpa only [zero_add, ← he] using hh
  have hprod := hπ.mul hv (M := 1) (N := M)
    (fun y => (abs_of_nonneg (A.pi_nonneg y)).trans_le (A.pi_le_one y)) hM
  let c (i : ι) := integralAverage (A.ball i) v
  have hsum := eucLip_finsetSum Finset.univ (fun i y => c i * A.weight i y)
    (fun i => |c i| * Lw i) (fun i _ => (hw i).smul (c i))
  refine ⟨1 * L + M * (∑ i, Lw i) + ∑ i, |c i| * Lw i, ?_, ?_⟩
  · have hM₀ := (abs_nonneg (v 0)).trans (hM 0)
    exact add_nonneg (add_nonneg (mul_nonneg zero_le_one hL)
      (mul_nonneg hM₀ (Finset.sum_nonneg fun i _ => hLw i)))
      (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hLw i))
  · have he : A.flat v = fun y => A.pi y * v y + ∑ i, c i * A.weight i y := by
      funext y
      simp only [flat, c, mul_comm (integralAverage (A.ball _) v)]
    rw [he]
    exact hprod.add hsum

private theorem centeredMaximal_le_of_ae_bound {f : Vec d → ℝ} {M : ℝ}
    (hM : ∀ᵐ y ∂volume, |f y| ≤ M) (x : Vec d) :
    centeredBallMaximal f x ≤ ENNReal.ofReal M := by
  apply iSup₂_le
  intro r hr
  have hp := (volume_euclideanBall_pos x hr).ne'
  have ht := volume_euclideanBall_ne_top x hr.le
  calc
    _ ≤ (volume (euclideanBall x r))⁻¹ *
        ∫⁻ _ in euclideanBall x r, ENNReal.ofReal M :=
      mul_le_mul_right (lintegral_mono_ae (ae_restrict_of_ae (hM.mono
        fun _ h => ENNReal.ofReal_le_ofReal h))) _
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, mul_left_comm,
        ENNReal.inv_mul_cancel hp ht, mul_one]

/-- The uniform a.e. gradient bound after flattening, including when the
unflattened gradient vanishes. -/
theorem exists_flat_gradient_bound (hd : 3 ≤ d) (C₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
      (A : SamplingFamily d ι Ω C₁) (u : H1Function Ω) {M : ℝ}, 0 ≤ M →
      (∀ᵐ y ∂volumeOn Ω, vecEuclideanNorm (u.grad y) ≤ M) →
      ∀ᵐ y ∂volumeOn Ω, vecEuclideanNorm ((A.flatH1 hΩ u).grad y) ≤ C * M := by
  obtain ⟨C, hC, hflat⟩ := flattening_i d hd C₁
  refine ⟨C, hC, ?_⟩
  intro ι _ Ω hΩ A u M hM h
  have h' := (ae_restrict_iff' (μ := volume) hΩ.measurableSet).mp h
  have hbound : ∀ᵐ y ∂volume, |Ω.indicator (fun z => vecEuclideanNorm (u.grad z)) y| ≤ M := by
    filter_upwards [h'] with y hy
    by_cases hz : y ∈ Ω
    · rw [indicator_of_mem hz, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact hy hz
    · rw [indicator_of_notMem hz, abs_zero]
      exact hM
  filter_upwards [(hflat hΩ A u).2.2.2] with y hy
  have hb : fieldMaximal Ω u.grad y ≤ ENNReal.ofReal M :=
    centeredMaximal_le_of_ae_bound hbound y
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hM)).mp
  rw [ENNReal.ofReal_mul hC.le]
  exact hy.trans (mul_le_mul_right hb _)

/-- The weak gradient carried by the flattening agrees with its
classical gradient when the flattened function is globally Lipschitz. -/
theorem flatH1_grad_ae_eq_classicalGradient (hΩ : IsOpen Ω) [IsFiniteMeasure (volumeOn Ω)]
    (v : H1Function Ω) {L M : ℝ} (hL : 0 ≤ L)
    (hLip : EucLip L (A.flat v)) (hM : ∀ y, |A.flat v y| ≤ M) :
    (A.flatH1 hΩ v).grad =ᵐ[volumeOn Ω] classicalGradient (A.flat v) := by
  let u := mulLip hΩ (H1Function.const (U := Ω) 1) hLip hL hM
  have he : (A.flatH1 hΩ v).toFun = u.toFun := by
    funext y
    rw [A.flatH1_apply]
    change A.flat v y = A.flat v y * 1
    rw [mul_one]
  have hg : u.grad = classicalGradient (A.flat v) := by
    funext y
    change A.flat v y • (0 : Vec d) + (1 : ℝ) • classicalGradient (A.flat v) y = _
    rw [smul_zero, one_smul, zero_add]
  rw [← hg]
  exact IsotropicDrift.Foundations.RoughDrift.grad_ae_eq_of_ae_eq hΩ _ _
    (he ▸ Filter.EventuallyEq.rfl)

end IsotropicDrift.Foundations.Flattening.SamplingFamily

end
