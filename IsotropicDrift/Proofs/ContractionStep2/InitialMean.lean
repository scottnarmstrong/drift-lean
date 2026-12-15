/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.ContractionStep2.FacesEnergy
import IsotropicDrift.Proofs.ContractionStep2.MeanBounds
import IsotropicDrift.Proofs.ContractionStep2.Realization
import IsotropicDrift.Foundations.ProbIndep.FieldSigma

/-! # Initial mean bound at the stage side (Section 10) -/

public section

open PDE Filter Set MeasureTheory Matrix
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem stage_mean_le_of_ae_cube_bound {Ω : Type} [MeasurableSpace Ω]
    {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d} {run : Run d} {n : ℕ}
    (hEnv : IsRandomEnvironment a bs) (hInd : InductionHypothesis p kit P (realize a bs) run n)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {z : Fin d → ℤ} {B : ℝ} (hB : 0 ≤ B)
    {A : Ω → Mat2 d} (hA : ∀ᵐ ω ∂P, IsCoarseGrainedMatrix (cube (latticePoint z) (p.S.r n))
      (cubeCoeff p.K (holes p (run.state n (realize a bs ω)).labels) (run.state n (realize a bs ω))
        (realize a bs ω) (run.sigma n) (cube (latticePoint z) (p.S.r n))) (A ω))
    (hInt : ∀ i j, Integrable (fun ω => A ω i j) P)
    (hbound : ∀ᵐ ω ∂P, LoewnerLE (A ω) (B • bSigma (run.sigma n))) :
    LoewnerLE (Foundations.expectedMatrix A P)
      ((1 + p.S.eps n + B * Real.exp (-(p.S.m n : ℝ) ^ 2)) • bSigma (run.sigma n)) := by
  obtain ⟨G, hG, hGeq⟩ := exists_fieldSigma_event_ae_eq hReal (hInd.h1_events.1 z)
  have hG' := (Foundations.fieldSigma_le hEnv _ _) _ hG
  have hbad : NullMeasurableSet {ω | ¬ good p kit run n z (realize a bs ω)} P :=
    (hG'.nullMeasurableSet.congr hGeq).compl
  have hσ : 0 < run.sigma n := by
    have h := (abs_le.mp hInd.h3_sigma).1
    have he := p.K.cEff_le
    linarith only [h, he]
  have hε : 0 ≤ p.S.eps n := by unfold ScaleParameters.eps ScaleParameters.r; positivity
  refine loewnerLE_expectedMatrix_of_rare_event P hbad A hInt hσ hε hB
    (Real.exp_nonneg _) (hInd.h5 z) ?_ hbound
  filter_upwards [hReal, hA] with ω hw hMat hg
  exact loewnerLE_stage_matrix_of_good hInd hw (not_not.mp hg) hMat

/-- Step 2 at side `r_n`: integrate the good-event estimate and the uniform
faces estimate. The constant precedes the construction parameters. -/
theorem stage_initial_mean_le (hd : 3 ≤ d)
    (hFacesE : ∃ C : ℝ, ForFacePairs d fun _ _ _ Q _ _ _ a => ∀ (p q : Vec d) (A : Mat2 d),
      IsCoarseGrainedMatrix Q a A →
      dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) ≤
        C * (vecNormSq p + vecNormSq q)) :
    ∃ B : ℝ, 0 ≤ B ∧ ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ z : Fin d → ℤ, ∀ Y : Mat2 d, IsMeanCoarseGrained P (cube (latticePoint z) (p.S.r n))
        (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω)) (X ω)
          (run.sigma n) (cube (latticePoint z) (p.S.r n))) Y →
        LoewnerLE Y ((1 + p.S.eps n + B * Real.exp (-(p.S.m n : ℝ) ^ 2)) • bSigma (run.sigma n)) := by
  obtain ⟨B, hB, hbound⟩ := stage_cube_energy_bound hd hFacesE
  refine ⟨B, hB, ?_⟩
  intro κ
  unfold ForHierarchyScales EventuallyDim at hbound
  unfold EventuallyDim
  filter_upwards [hbound] with γA h
  filter_upwards [h] with cEff h
  filter_upwards [h] with rSep h
  filter_upwards [h] with cShell h
  filter_upwards [h] with cB h
  filter_upwards [h] with cCap h
  filter_upwards [h] with cDep h
  filter_upwards [h] with c0 h
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize h K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  unfold EventuallyScales at h ⊢
  filter_upwards [h] with m h
  have hPos : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hLt : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η < K.c0 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds K.c0_pos)
  filter_upwards [h, hPos, hLt] with η h hη hη'
  intro S hm Lam hLam hLamη Ω _ P _ a bs hEnv _ hEll hscale _ kit _ run n hRun hInd z Y hY
  obtain ⟨A, hA, hInt, rfl⟩ := hY
  have hReal := ae_realize_mem_of_pos (by omega : 0 < d) hη.le hEnv hEll hscale
  have hL : Lam ≤ 1 + K.c0 := hLamη.trans (add_le_add_right hη'.le _)
  have hc : ∀ᵐ ω ∂P, LoewnerLE (A ω) (B • bSigma (run.sigma n)) := by
    filter_upwards [hReal, hA] with ω hw hMat
    exact h S hm E η Lam hLam hL P (realize a bs) kit run n hRun hInd
      (realize a bs ω) hw (latticePoint z) (S.r n) (by unfold ScaleParameters.r; positivity) (A ω) hMat
  exact stage_mean_le_of_ae_cube_bound hEnv hInd hReal hB hA hInt hc

end IsotropicDrift.Construction
