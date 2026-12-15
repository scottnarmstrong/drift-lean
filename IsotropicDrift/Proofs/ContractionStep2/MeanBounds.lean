/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Foundations.CoarseGrainedMore.ExpectedMatrix
import IsotropicDrift.Proofs.ContractionStep.Scalar
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionApplications
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Mean Loewner bounds and reference scalar increments (Section 10) -/

public section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem quad_smul (v : Vec2 d) (t : ℝ) (A : Mat2 d) :
    v ⬝ᵥ (t • A) *ᵥ v = t * (v ⬝ᵥ A *ᵥ v) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem quad_bSigma_nonneg (v : Vec2 d) {σ : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ v ⬝ᵥ Construction.bSigma σ *ᵥ v := by
  rw [← Sum.elim_comp_inl_inr v]
  change 0 ≤ _ ⬝ᵥ Foundations.bSigma σ *ᵥ _
  rw [dotProduct_bSigma_mulVec]
  exact add_nonneg
    (mul_nonneg hσ (Finset.sum_nonneg fun i _ => mul_self_nonneg (v (Sum.inl i))))
    (mul_nonneg (inv_nonneg.mpr hσ) (Finset.sum_nonneg fun i _ => mul_self_nonneg (v (Sum.inr i))))

/-- Integrating a uniform bound and the stronger bound off a rare event gives
the initial mean estimate of the paper. -/
theorem loewnerLE_expectedMatrix_of_rare_event {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {bad : Set Ω} (hbad : NullMeasurableSet bad P)
    (A : Ω → Mat2 d) (hInt : ∀ i j, Integrable (fun ω => A ω i j) P)
    {σ ε C δ : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hprob : P bad ≤ ENNReal.ofReal δ)
    (hgood : ∀ᵐ ω ∂P, ω ∉ bad → LoewnerLE (A ω) ((1 + ε) • Construction.bSigma σ))
    (hall : ∀ᵐ ω ∂P, LoewnerLE (A ω) (C • Construction.bSigma σ)) :
    LoewnerLE (expectedMatrix A P) ((1 + ε + C * δ) • Construction.bSigma σ) := by
  classical
  intro v
  let b := v ⬝ᵥ Construction.bSigma σ *ᵥ v
  have hb : 0 ≤ b := quad_bSigma_nonneg v hσ.le
  let I := bad.indicator (fun _ : Ω => C * b)
  have hi : Integrable I P := (integrable_const (C * b)).indicator₀ hbad
  have hv : Integrable (fun ω => v ⬝ᵥ A ω *ᵥ v) P := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hInt i j).mul_const (v j)).const_mul (v i)
  have hpoint : ∀ᵐ ω ∂P, (v ⬝ᵥ A ω *ᵥ v) ≤ (1 + ε) * b + I ω := by
    filter_upwards [hgood, hall] with ω hg ha
    by_cases hw : ω ∈ bad
    · rw [show I ω = C * b from indicator_of_mem hw _]
      exact ((ha v).trans_eq (quad_smul _ _ _)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) hb))
    · rw [show I ω = 0 from indicator_of_notMem hw _, add_zero]
      exact (hg hw v).trans_eq (quad_smul _ _ _)
  have hmono := integral_mono_ae hv ((integrable_const ((1 + ε) * b)).add hi) hpoint
  change (∫ ω, v ⬝ᵥ A ω *ᵥ v ∂P) ≤ ∫ ω, (1 + ε) * b + I ω ∂P at hmono
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul] at hmono
  have hI : ∫ ω, I ω ∂P = (P bad).toReal * (C * b) := by
    change (∫ ω, bad.indicator (fun _ => C * b) ω ∂P) = _
    rw [integral_indicator₀ hbad, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
  have hδ' : (P bad).toReal ≤ δ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
    rwa [ENNReal.toReal_ofReal hδ] at hh
  rw [quad_smul, quadratic_expectedMatrix A hInt]
  calc
    _ ≤ (1 + ε) * b + (P bad).toReal * (C * b) := hI ▸ hmono
    _ ≤ (1 + ε) * b + δ * (C * b) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hδ' (mul_nonneg hC hb)) _
    _ = _ := by change (1 + ε) * b + δ * (C * b) = (1 + ε + C * δ) * b; ring

/-- The good event supplies the sharper bound at side `r_n` (Section 10). -/
theorem loewnerLE_stage_matrix_of_good {Ω : Type*} [MeasurableSpace Ω]
    {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} {X : Ω → Realization d}
    {run : Run d} {n : ℕ} (hInd : InductionHypothesis p kit P X run n)
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) {z : Fin d → ℤ}
    (hg : good p kit run n z ω) {A : Mat2 d}
    (hA : IsCoarseGrainedMatrix (cube (latticePoint z) (p.S.r n))
      (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
        (cube (latticePoint z) (p.S.r n))) A) :
    LoewnerLE A ((1 + p.S.eps n) • Construction.bSigma (run.sigma n)) := by
  have hs : p.rShifted (n + 2 - 0) = p.S.r n := rfl
  have he : p.epsLadder n 0 = p.S.eps n := by
    change 1 * p.S.eps n = p.S.eps n
    exact one_mul _
  have hb := (hInd.h4 ω hω z hg).2.1 0 (by omega) z (by
    rw [hs]
    exact DriftLimit.cube_subset_cube _ (by
      have hr : 0 ≤ p.S.r n := by unfold ScaleParameters.r; positivity
      linarith only [hr])) (Or.inl rfl)
  rw [hs, he] at hb
  obtain ⟨_, B, hB, hEx⟩ := hb
  have hAB : A = B := by
    apply IsCoarseGrained.unique (isCoarseGrainedMatrix_iff_isCoarseGrained _ |>.mp hA)
    exact (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hB
  have hσ : 0 < run.sigma n := by
    have h := (abs_le.mp hInd.h3_sigma).1
    have hc := p.K.cEff_le
    linarith only [h, hc]
  have hε : 0 ≤ p.S.eps n := by unfold ScaleParameters.eps ScaleParameters.r; positivity
  have hpsd := (matrixExcess_le_iff hA.1 hσ hε).mp (hAB ▸ hEx)
  intro v
  have hv := quadratic_of_posSemidef hpsd v
  rwa [sub_mulVec, dotProduct_sub, sub_nonneg] at hv

/-- The expected swap bound and the mean upper bound give the estimate for the
reference scalar supplied by the run, without choosing a new scalar. -/
theorem step_reference_ratios_of_mean_upper {Ω : Type*} [MeasurableSpace Ω]
    {p : ConstructionParams d} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Realization d} {run : Run d} {n : ℕ} (hd : 0 < d)
    (href : IsStepReferenceScalar p P X run n) (hσ : 0 < run.sigma n)
    (hdata : ∀ᵐ ω ∂P, IsCGData (cube 0 (p.S.r (n + 1)))
      (cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω)) (X ω)
        (run.sigma n) (cube 0 (p.S.r (n + 1)))))
    {x : ℝ} (hupper : ∀ Y : Mat2 d, IsMeanCoarseGrained P (cube 0 (p.S.r (n + 1)))
      (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω)) (X ω)
        (run.sigma n) (cube 0 (p.S.r (n + 1)))) Y →
      LoewnerLE Y ((1 + x) • Construction.bSigma (run.sigma n))) :
    0 < run.sigma (n + 1) ∧ run.sigma (n + 1) / run.sigma n ≤ 1 + x ∧
      run.sigma n / run.sigma (n + 1) ≤ 1 + x := by
  obtain ⟨Y, hY, hscalar⟩ := href
  have hmean := hupper Y hY
  obtain ⟨A, hA, hInt, rfl⟩ := hY
  let Q := cube (0 : PDE.Vec d) (p.S.r (n + 1))
  have hQ := PoincareForms.isOpenBoundedConvexDomain_cube (0 : PDE.Vec d) (p.S.r (n + 1))
  have hR : 0 < p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
  have hne : Q.Nonempty := by
    change (cube (0 : PDE.Vec d) (p.S.r (n + 1))).Nonempty
    rw [PoincareForms.cube_eq_metric_ball _ hR]
    exact ⟨0, Metric.mem_ball_self (half_pos hR)⟩
  have hSwap := (expected_coarseGrained_swapBound hQ.isOpen hQ.isBoundedDomain.isBounded hne
    (by
      filter_upwards [hdata, hA] with ω hω hMat
      exact ⟨(isCGData_iff_exists_ellipticOn.mp hω).2.2,
        (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat⟩) hInt).2.2
  have hσ' : 0 < run.sigma (n + 1) := by
    obtain ⟨a, b, ha, hb, _, _, h⟩ := hscalar
    rw [h]
    exact Real.sqrt_pos.mpr (div_pos ha hb)
  exact ⟨hσ', reference_ratios_le_of_swapBound hd hσ hscalar hSwap hmean⟩

end IsotropicDrift.Construction
