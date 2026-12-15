/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.Collar
public import IsotropicDrift.Foundations.DeRham.CurrentCutoff
import IsotropicDrift.Foundations.RoughGradient.Embedding

/-!
# The scalar datum of a sweep collar

The mean-zero cutoff source in Section 8 vanishes on the original
ball and outside the larger solve ball. In particular the estimate
for its exterior restriction uses only the current on the collar.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham IsotropicDrift.Construction

variable {d : ℕ}

private theorem cutoffDivergence_eq_vecDot (η : Vec d → ℝ) (F : Vec d → Vec d) (x : Vec d) :
    cutoffDivergence η F x = vecDot (classicalGradient η x) (F x) := by
  rw [vecDot_comm]
  rfl

/-- The collar source is a measurable, compactly supported scalar
datum of mean zero on the ambient space (Section 8). -/
theorem sweepCollar_data (c : Vec d) {b R : ℝ} (hb : 0 < b) (hbR : b < R)
    {F : Vec d → Vec d} (hFm : Measurable F) (hsol : IsDivFreeOn (euclideanBall c R) F) :
    let s := cutoffDivergence (sweepCollar c b R) F
    Measurable s ∧ (∀ x ∉ euclideanBall c R, s x = 0) ∧
      (∀ x ∈ euclideanBall c b, s x = 0) ∧ (∫ x, s x) = 0 := by
  intro s
  let η := sweepCollar c b R
  obtain ⟨hη, _, hηs, _, _, _⟩ := sweepCollar_spec c hb hbR
  have hm : Measurable s := by
    unfold s cutoffDivergence
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hFm).mul
        (((hη.continuous_fderiv (by simp)).clm_apply continuous_const).measurable)
  have hzero (x : Vec d) (hx : x ∉ euclideanBall c R) : s x = 0 := by
    have hderiv : fderiv ℝ η x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h => hx (hηs h))
    simp only [s, cutoffDivergence, show sweepCollar c b R = η from rfl, hderiv,
      zero_apply, mul_zero, Finset.sum_const_zero]
  refine ⟨hm, hzero, ?_, ?_⟩
  · intro x hx
    change cutoffDivergence η F x = 0
    rw [cutoffDivergence_eq_vecDot, sweepCollar_gradient_eq_zero_on_plateau c hb hbR
      (euclideanBall_mono hb.le (by linarith only [hbR]) hx)]
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    simpa only [s, cutoffDivergence_eq_vecDot] using
      integral_sweepCollar_source_eq_zero c hb hbR hsol

/-- The bound at Section 8 holds for the raw norm of the
cutoff source on each measurable restriction. -/
theorem sweepCollar_data_bound (c : Vec d) {b R : ℝ} (hb : 0 < b) (hbR : b < R)
    {F : Vec d → Vec d} (hFm : Measurable F) (hsol : IsDivFreeOn (euclideanBall c R) F)
    (E : Set (Vec d)) (p : ℝ≥0∞)
    (hF : VecMemLp p (euclideanBall c R) F) :
    let s := cutoffDivergence (sweepCollar c b R) F
    MemLp s p volume ∧
      eLpNorm s p (volumeOn E) ≤
        ENNReal.ofReal (64 / (R - b)) * vecLpNorm p (E \ euclideanBall c b) F := by
  intro s
  obtain ⟨hsm, hsU, hsB, _⟩ := sweepCollar_data c hb hbR hFm hsol
  have hsn (V : Set (Vec d)) : eLpNorm s p (volumeOn V) ≤
      ENNReal.ofReal (64 / (R - b)) * vecLpNorm p V F := by
    have h := sweepCollar_source_eLpNorm_le c hb hbR V p F hFm.aemeasurable
    have hs : s = fun x => vecDot (classicalGradient (sweepCollar c b R) x) (F x) :=
      funext (cutoffDivergence_eq_vecDot (sweepCollar c b R) F)
    rw [hs]
    exact h
  let U := euclideanBall c R
  let B := euclideanBall c b
  have hU : MeasurableSet U := measurableSet_euclideanBall c R
  have hB : MeasurableSet B := measurableSet_euclideanBall c b
  have hem (V : Set (Vec d)) (hzero : ∀ x ∉ V, s x = 0) : V.indicator s = s := by
    funext x
    by_cases hx : x ∈ V
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hzero x hx]
  have hmem : MemLp s p volume := by
    rw [memLp_iff]
    rw [← hem U hsU, eLpNorm_indicator_eq_eLpNorm_restrict hU]
    exact (hsn U).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (RoughGradient.memLp_vecEuclideanNorm hF).eLpNorm_lt_top)
  refine ⟨hmem, ?_⟩
  have he : Bᶜ.indicator s = s := hem _ (fun x hx => hsB x (not_not.mp hx))
  rw [← he, volumeOn, eLpNorm_indicator_eq_eLpNorm_restrict hB.compl,
    Measure.restrict_restrict hB.compl, inter_comm, ← Set.sdiff_eq]
  exact hsn (E \ B)

end IsotropicDrift.Foundations.SweepCore
