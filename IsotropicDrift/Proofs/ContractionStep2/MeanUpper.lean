/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Foundations.CoarseGrainedMore.ExpectedMatrix
import IsotropicDrift.Proofs.ContractionStep2.MeanBounds
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionApplications
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionSigma
import IsotropicDrift.Foundations.CoarseGrainedMore.Excess
import IsotropicDrift.Proofs.ContractionStep2.Realization
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The mean of a parent cube matrix from the tile matrices (Section 10, Step 2)

A pointwise comparison of the parent matrix with the weighted tile matrices and the good-event
bound on each tile give the upper bound of the mean, without any measurability of the tile
matrices. -/

public section

open PDE Filter Set MeasureTheory Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem quad_smul' (v : Vec2 d) (t : ℝ) (A : Mat2 d) :
    v ⬝ᵥ (t • A) *ᵥ v = t * (v ⬝ᵥ A *ᵥ v) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem quad_bSigma_nonneg' (v : Vec2 d) {σ : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ v ⬝ᵥ Construction.bSigma σ *ᵥ v := by
  rw [← Sum.elim_comp_inl_inr v]
  change 0 ≤ _ ⬝ᵥ Foundations.bSigma σ *ᵥ _
  rw [dotProduct_bSigma_mulVec]
  exact add_nonneg
    (mul_nonneg hσ (Finset.sum_nonneg fun i _ => mul_self_nonneg (v (Sum.inl i))))
    (mul_nonneg (inv_nonneg.mpr hσ) (Finset.sum_nonneg fun i _ => mul_self_nonneg (v (Sum.inr i))))

/-- The mean of the parent matrix is bounded by the weighted good-event bound of the tile
matrices and the gluing error. -/
theorem mean_upper_of_tiles {Ω : Type} [MeasurableSpace Ω]
    {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d} {run : Run d} {n : ℕ}
    (hEnv : IsRandomEnvironment a bs) (hInd : InductionHypothesis p kit P (realize a bs) run n)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {ι : Type} [Fintype ι] (zt : ι → Fin d → ℤ) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∑ i, w i ≤ 1) {Bf δ : ℝ} (hBf : 0 ≤ Bf)
    (hdata : ∀ ω, InRealizationSpace p.Lam ω → ∀ i,
      IsCGData (cube (latticePoint (zt i)) (p.S.r n))
        (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
          (cube (latticePoint (zt i)) (p.S.r n))))
    (hbound : ∀ ω, InRealizationSpace p.Lam ω → ∀ i (A : Mat2 d),
      IsCoarseGrainedMatrix (cube (latticePoint (zt i)) (p.S.r n))
        (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
          (cube (latticePoint (zt i)) (p.S.r n))) A →
      LoewnerLE A (Bf • bSigma (run.sigma n)))
    {W : Set (Vec d)} {A : Ω → Mat2 d}
    (hA : ∀ᵐ ω ∂P, IsCoarseGrainedMatrix W
      (cubeCoeff p.K (holes p (run.state n (realize a bs ω)).labels) (run.state n (realize a bs ω))
        (realize a bs ω) (run.sigma n) W) (A ω))
    (hInt : ∀ i j, Integrable (fun ω => A ω i j) P)
    (hglue : ∀ ω, InRealizationSpace p.Lam ω → ∀ (A : Mat2 d) (As : ι → Mat2 d),
      IsCoarseGrainedMatrix W
        (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n) W) A →
      (∀ i, IsCoarseGrainedMatrix (cube (latticePoint (zt i)) (p.S.r n))
        (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
          (cube (latticePoint (zt i)) (p.S.r n))) (As i)) →
      ∀ v : Vec2 d, v ⬝ᵥ A *ᵥ v ≤ ∑ i, w i * (v ⬝ᵥ As i *ᵥ v) +
        δ * (v ⬝ᵥ bSigma (run.sigma n) *ᵥ v)) :
    LoewnerLE (Foundations.expectedMatrix A P)
      ((1 + p.S.eps n + Bf * Real.exp (-(p.S.m n : ℝ) ^ 2) + δ) • bSigma (run.sigma n)) := by
  classical
  have hσ : 0 < run.sigma n := by
    have h := (abs_le.mp hInd.h3_sigma).1
    have he := p.K.cEff_le
    linarith only [h, he]
  have hε : 0 ≤ p.S.eps n := by unfold ScaleParameters.eps ScaleParameters.r; positivity
  have hbad (i : ι) : NullMeasurableSet {ω | ¬ good p kit run n (zt i) (realize a bs ω)} P := by
    obtain ⟨G, hG, hGeq⟩ := exists_fieldSigma_event_ae_eq hReal (hInd.h1_events.1 (zt i))
    have hG' := (Foundations.fieldSigma_le hEnv _ _) _ hG
    exact (hG'.nullMeasurableSet.congr hGeq).compl
  intro v
  let b := v ⬝ᵥ Construction.bSigma (run.sigma n) *ᵥ v
  have hb : 0 ≤ b := quad_bSigma_nonneg' v hσ.le
  let I (i : ι) := {ω | ¬ good p kit run n (zt i) (realize a bs ω)}.indicator
    (fun _ : Ω => Bf * b)
  have hi (i : ι) : Integrable (I i) P := (integrable_const (Bf * b)).indicator₀ (hbad i)
  have hv : Integrable (fun ω => v ⬝ᵥ A ω *ᵥ v) P := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hInt i j).mul_const (v j)).const_mul (v i)
  let R (ω : Ω) := (1 + p.S.eps n) * b + δ * b + ∑ i, w i * I i ω
  have hR : Integrable R P :=
    ((integrable_const _).add (integrable_const _)).add
      (integrable_finsetSum _ fun i _ => (hi i).const_mul (w i))
  have hpoint : ∀ᵐ ω ∂P, v ⬝ᵥ A ω *ᵥ v ≤ R ω := by
    filter_upwards [hReal, hA] with ω hω hMat
    have hMat' := hMat
    have hAs (i : ι) : v ⬝ᵥ (coarseGrainedMatrix _ _ (hdata _ hω i)) *ᵥ v ≤
        (1 + p.S.eps n) * b + I i ω := by
      have hspec := (coarseGrainedMatrix_spec (hdata _ hω i)).1
      by_cases hg : good p kit run n (zt i) (realize a bs ω)
      · have h := loewnerLE_stage_matrix_of_good hInd hω hg hspec v
        rw [quad_smul'] at h
        simp only [I, indicator_of_notMem (show ω ∉ {ω | ¬ good p kit run n (zt i) (realize a bs ω)} from not_not.mpr hg), add_zero]
        exact h
      · have h := hbound _ hω i _ hspec v
        rw [quad_smul'] at h
        have hI : I i ω = Bf * b := indicator_of_mem hg _
        rw [hI]
        nlinarith only [h, hb, hε]
    have hg := hglue _ hω (A ω) (fun i => coarseGrainedMatrix _ _ (hdata _ hω i)) hMat'
      (fun i => (coarseGrainedMatrix_spec (hdata _ hω i)).1) v
    have hsum : ∑ i, w i * (v ⬝ᵥ (coarseGrainedMatrix _ _ (hdata _ hω i)) *ᵥ v) ≤
        ∑ i, w i * ((1 + p.S.eps n) * b + I i ω) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAs i) (hw0 i)
    have hexp : ∑ i, w i * ((1 + p.S.eps n) * b + I i ω) =
        (∑ i, w i) * ((1 + p.S.eps n) * b) + ∑ i, w i * I i ω := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    have hle : (∑ i, w i) * ((1 + p.S.eps n) * b) ≤ (1 + p.S.eps n) * b :=
      mul_le_of_le_one_left (by positivity) hw
    change v ⬝ᵥ A ω *ᵥ v ≤ (1 + p.S.eps n) * b + δ * b + ∑ i, w i * I i ω
    linarith only [hg, hsum, hexp, hle]
  have hmono := integral_mono_ae hv hR hpoint
  change (∫ ω, v ⬝ᵥ A ω *ᵥ v ∂P) ≤ ∫ ω, R ω ∂P at hmono
  have hIint (i : ι) : ∫ ω, I i ω ∂P ≤ Bf * b * Real.exp (-(p.S.m n : ℝ) ^ 2) := by
    have h5 := hInd.h5 (zt i)
    have hEq : ∫ ω, I i ω ∂P = (P {ω | ¬ good p kit run n (zt i) (realize a bs ω)}).toReal *
        (Bf * b) := by
      change (∫ ω, {ω | ¬ good p kit run n (zt i) (realize a bs ω)}.indicator
        (fun _ => Bf * b) ω ∂P) = _
      rw [integral_indicator₀ (hbad i), integral_const, Measure.real,
        Measure.restrict_apply_univ, smul_eq_mul]
    rw [hEq]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h5
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hh
    calc _ ≤ Real.exp (-(p.S.m n : ℝ) ^ 2) * (Bf * b) :=
          mul_le_mul_of_nonneg_right hh (mul_nonneg hBf hb)
      _ = _ := by ring
  have hRint : ∫ ω, R ω ∂P = (1 + p.S.eps n) * b + δ * b + ∑ i, w i * ∫ ω, I i ω ∂P := by
    change (∫ ω, ((1 + p.S.eps n) * b + δ * b + ∑ i, w i * I i ω) ∂P) = _
    have h1 : Integrable (fun _ : Ω => (1 + p.S.eps n) * b + δ * b) P := integrable_const _
    have h2 : Integrable (fun ω => ∑ i, w i * I i ω) P :=
      integrable_finsetSum _ fun i _ => (hi i).const_mul (w i)
    rw [integral_add h1 h2, integral_const, integral_finsetSum _ fun i _ => (hi i).const_mul (w i)]
    simp only [probReal_univ, one_smul, integral_const_mul]
  have hfin : ∑ i, w i * ∫ ω, I i ω ∂P ≤ Bf * b * Real.exp (-(p.S.m n : ℝ) ^ 2) := by
    calc _ ≤ ∑ i, w i * (Bf * b * Real.exp (-(p.S.m n : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hIint i) (hw0 i)
      _ = (∑ i, w i) * (Bf * b * Real.exp (-(p.S.m n : ℝ) ^ 2)) := by rw [Finset.sum_mul]
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hw (by have := Real.exp_nonneg (-(p.S.m n : ℝ) ^ 2); positivity)
      _ = _ := one_mul _
  rw [quad_smul', quadratic_expectedMatrix A hInt]
  change (∫ ω, v ⬝ᵥ A ω *ᵥ v ∂P) ≤ (1 + p.S.eps n + Bf * Real.exp (-(p.S.m n : ℝ) ^ 2) + δ) * b
  linarith only [hmono, hRint, hfin]

end IsotropicDrift.Construction
