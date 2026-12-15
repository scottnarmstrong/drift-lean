/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.StageZero.ExcessFailure
public import IsotropicDrift.Construction.Constants
import IsotropicDrift.Foundations.StageZero.Assembly
import IsotropicDrift.Foundations.StageZero.Drift

/-! # The probability clause of the stage-zero induction -/

public section

open MeasureTheory Matrix
open scoped ENNReal MatrixOrder

namespace IsotropicDrift.StageZero

open Foundations

/-- The hierarchy-free H5 conclusion of Proposition p.stagezero
(Section 3, Section 10), for the good event of
Section 6. The amplitude hypothesis is e.ded.eta0 (Section 10).
The explicit contraction input is t.contraction (Section 4)
at the three tile scales and the reference scalar at m₀. -/
theorem stage_zero_h5 {d : ℕ} (hd : 3 ≤ d) :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ (K : DimensionalConstants d) (C : ℝ), 0 ≤ C →
      ∀ α : ℝ, 1 < α → ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase →
        ∀ η : ℝ, 0 < η →
        η ≤ ((1 / 10 ^ 4) * S.eps 0 * S.bigL 0 ^ (-(5 / 4 : ℝ))) /
          (3 * Cb * S.r 0 * ((S.m 0 : ℝ) ^ 2 + 1)) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d),
          IsRandomEnvironment a bs → Stationarity P a bs → ScaleDecomposition P 1 η α a bs →
          ∀ (hData : ∀ (x : PDE.Vec d) (R : ℝ), 0 < R → ∀ ω, IsCGData (cube x R) (a ω)),
            (∀ᵐ ω ∂P, ∀ᵐ x ∂volume, 1 ≤ PDE.symmPart (a ω x) ∧
              PDE.symmPart (a ω x) + (PDE.skewPart (a ω x))ᵀ * (PDE.symmPart (a ω x))⁻¹ *
                PDE.skewPart (a ω x) ≤ (1 + K.c0) • 1) →
            ∀ (z : Fin d → ℤ) (σ : ℝ), 1 ≤ σ → σ ≤ 1 + K.c0 →
            (∀ j : Fin 3, matrixExcess (expectedMatrix (fun ω => coarseGrainedMatrix _ _
              (hData 0 (3 ^ (S.mShifted j / 2)) (by positivity) ω)) P) σ ≤
                C * (3 : ℝ) ^ (-K.gammaA * ((S.mShifted j / 2 : ℕ) : ℝ)) * Real.sqrt K.c0) →
            let ε (j : Fin 3) :=
              Construction.ConstructionParams.epsFactor (2 - j.val) *
                (((3 : ℝ) ^ S.mShifted j) ^ (-K.tau α) / 10 ^ 4)
            P {ω | ¬ (
              (∀ (j : Fin 3) (y : Fin d → ℤ),
                cube (latticePoint y) ((3 : ℝ) ^ S.mShifted j) ⊆ cube (latticePoint z) (4 * S.r 0) →
                ExcessAtMost (cube (latticePoint y) ((3 : ℝ) ^ S.mShifted j)) (a ω) σ (ε j)) ∧
              (∀ x : PDE.Vec d, cube x (S.r 0) ⊆ cube (latticePoint z) (4 * S.r 0) →
                ENNReal.ofReal (S.r 0) * avgLpNorm (2 * d : ℕ) (cube x (S.r 0))
                  (fun y => PDE.vecEuclideanNorm (bs (S.m 0) ω y)) ≤
                  ENNReal.ofReal ((1 / 10 ^ 4) * S.eps 0 * S.bigL 0 ^ (-(5 / 4 : ℝ)))))} ≤
              ENNReal.ofReal (Real.exp (-(S.m 0 : ℝ) ^ 2)) := by
  classical
  obtain ⟨Cb, hCb, hDrift⟩ := drift_failure d hd
  refine ⟨Cb, hCb, ?_⟩
  intro K C hC α hα
  obtain ⟨M, hM⟩ := excess_failure hd K C hC hα
  refine ⟨M, ?_⟩
  intro S hbase η hη hηmax Ω _ P _ a bs henv hstat hscale hData ha z σ hσ hσu hcontr ε
  have hε (j : Fin 3) : (1 / 10 ^ 4 : ℝ) * ((3 : ℝ) ^ S.mShifted j) ^ (-K.tau α) ≤ ε j := by
    have hfac : 1 ≤ Construction.ConstructionParams.epsFactor (2 - j.val) := by
      fin_cases j <;> norm_num [Construction.ConstructionParams.epsFactor]
    dsimp [ε]
    calc
      _ = ((3 : ℝ) ^ S.mShifted j) ^ (-K.tau α) / 10 ^ 4 := by ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hfac
  let E : Set Ω := {ω | ∀ (j : Fin 3) (y : Fin d → ℤ),
    cube (latticePoint y) ((3 : ℝ) ^ S.mShifted j) ⊆ cube (latticePoint z) (4 * S.r 0) →
    ExcessAtMost (cube (latticePoint y) ((3 : ℝ) ^ S.mShifted j)) (a ω) σ (ε j)}
  let D : Set Ω := {ω | ∀ x : PDE.Vec d, cube x (S.r 0) ⊆ cube (latticePoint z) (4 * S.r 0) →
    ENNReal.ofReal (S.r 0) * avgLpNorm (2 * d : ℕ) (cube x (S.r 0))
      (fun y => PDE.vecEuclideanNorm (bs (S.m 0) ω y)) ≤
      ENNReal.ofReal ((1 / 10 ^ 4) * S.eps 0 * S.bigL 0 ^ (-(5 / 4 : ℝ)))}
  have hE : P Eᶜ ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-(S.m 0 : ℝ) ^ 2)) := by
    have h := hM S hbase P a bs henv hstat η hscale hData ha z σ ε hσ hσu hε hcontr
    simpa only [E, Set.compl_ofPred, not_forall, not_imp, exists_prop] using h
  have hD : P Dᶜ ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-(S.m 0 : ℝ) ^ 2)) := by
    have h := hDrift α hα η hη Ω P a bs henv hscale (S.m 0) z (S.eps 0) (S.bigL 0) hηmax
    simpa only [D, Set.compl_ofPred, not_forall, not_imp, not_le, exists_prop, ScaleParameters.r] using h
  exact failure_of_inter P (S.m 0) E D hE hD

end IsotropicDrift.StageZero
