/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Proofs.ContractionStep2.FacesEnergy
import IsotropicDrift.Proofs.ContractionStep2.MeanBounds
import IsotropicDrift.Proofs.ContractionStep2.Realization

/-! # A uniform reference ratio for the deterministic excess estimate (Section 10) -/

public section

open PDE Filter Set MeasureTheory Matrix
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The uniform faces bound yields a dimensional bound on the two reference
ratios. For the deterministic excess estimate, this factor can be absorbed
into the gluing error by taking the base scale sufficiently large. -/
theorem stage_reference_ratio_bound (hd : 3 ≤ d)
    (hFacesE : ∃ C : ℝ, ForFacePairs d fun _ _ _ Q _ _ _ a => ∀ (p q : Vec d) (A : Mat2 d),
      IsCoarseGrainedMatrix Q a A →
      dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) ≤
        C * (vecNormSq p + vecNormSq q)) :
    ∃ B : ℝ, 1 ≤ B ∧ ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      0 < run.sigma n ∧ 0 < run.sigma (n + 1) ∧
        run.sigma (n + 1) / run.sigma n ≤ B ∧ run.sigma n / run.sigma (n + 1) ≤ B := by
  obtain ⟨B, hB, hbound⟩ := stage_cube_energy_bound hd hFacesE
  refine ⟨1 + B, le_add_of_nonneg_right hB, ?_⟩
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
  intro S hm Lam hLam hLamη Ω _ P _ a bs hEnv _ hEll hscale _ kit _ run n hRun hInd href
  have hReal := ae_realize_mem_of_pos (by omega : 0 < d) hη.le hEnv hEll hscale
  have hL : Lam ≤ 1 + K.c0 := hLamη.trans (add_le_add_right hη'.le _)
  have hσ : 0 < run.sigma n := by
    have hh := (abs_le.mp hInd.h3_sigma).1
    linarith only [hh, K.cEff_le]
  have hdata := hReal.mono fun ω hw => isCGData_cubeCoeff_of_induction
    hRun hInd hLam hw 0 (S.r (n + 1))
  refine ⟨hσ, step_reference_ratios_of_mean_upper (by omega) href hσ hdata (x := B) ?_⟩
  intro Y hY
  obtain ⟨A, hA, hInt, rfl⟩ := hY
  have hc : ∀ᵐ ω ∂P, LoewnerLE (A ω) (B • bSigma (run.sigma n)) := by
    filter_upwards [hReal, hA] with ω hw hMat
    exact h S hm E η Lam hLam hL P (realize a bs) kit run n hRun hInd
      (realize a bs ω) hw 0 (S.r (n + 1)) (by unfold ScaleParameters.r; positivity) (A ω) hMat
  have h2 :=
    loewnerLE_expectedMatrix_of_rare_event P nullMeasurableSet_univ A hInt hσ
      (ε := 0) (δ := 1) le_rfl hB zero_le_one
      (by rw [measure_univ, ENNReal.ofReal_one])
      (Filter.Eventually.of_forall fun _ h => (h (mem_univ _)).elim) hc
  simp only [add_zero, mul_one] at h2
  exact h2

end IsotropicDrift.Construction
