/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.StageBounds
import IsotropicDrift.Proofs.UpdateSteps.Sobolev
import IsotropicDrift.Proofs.RecordsBuild.Stages

/-!
# Stage data of the run at every realization (Section 3, Section 15)

For a run satisfying `𝒮(n)` for all `n`, the stage data of `t.structure` hold at every realization,
also outside the realization space, where the state is the initial one.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction.StructureInternal

variable {d : ℕ}

/-- Outside the realization space the state is the initial one. -/
theorem state_eq_initial_of_not_mem {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d}
    (hrun : IsRun p kit P X run) {ω : Realization d} (hω : ¬ InRealizationSpace p.Lam ω)
    (n : ℕ) : run.state n ω = State.initial := by
  cases n with
  | zero => exact hrun.state_zero ω
  | succ n => exact (hrun.off n ω hω).1

/-- The reference scalar lies in `[1/2, 2]` (from (H3)). -/
theorem sigma_mem {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hI : InductionHypothesis p kit P X run n) : 1 / 2 ≤ run.sigma n ∧ run.sigma n ≤ 2 := by
  have h := abs_le.mp hI.h3_sigma
  have hc := p.K.cEff_le
  constructor <;> linarith only [h.1, h.2, hc]

/-- The density is positive at every realization (from (H3) and the initial state). -/
theorem rho_pos {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d}
    (hrun : IsRun p kit P X run) {n : ℕ} (hI : InductionHypothesis p kit P X run n)
    (ω : Realization d) (x : PDE.Vec d) : 0 < (run.state n ω).fields.rho x := by
  by_cases hω : InRealizationSpace p.Lam ω
  · exact (hI.h3 ω hω).2.2.1 x
  · rw [state_eq_initial_of_not_mem hrun hω n]
    exact one_pos

/-- The stage data of `t.structure` hold at every realization. -/
theorem isStageData {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d}
    (hrun : IsRun p kit P X run) {n : ℕ} (hI : InductionHypothesis p kit P X run n)
    (ω : Realization d) :
    IsStageData p.S n (run.sigma n) (run.state n ω).fields.rho (run.state n ω).fields.drho
      (run.state n ω).fields.h (run.state n ω).fields.dh (run.state n ω).labels := by
  have hrep := (hrun.representative n ω).1
  obtain ⟨hρW, hhW⟩ := hrep.isW1pLocWithGrad
  have hσ := sigma_mem hI
  refine ⟨hσ.1, hσ.2, hrep.1, rho_pos hrun hI ω, hρW, ?_, hhW, ?_⟩
  · by_cases hω : InRealizationSpace p.Lam ω
    · exact (hI.h3 ω hω).2.2.2.1
    · intro x
      rw [state_eq_initial_of_not_mem hrun hω n]
      simp [State.initial, FieldPair.one]
  · by_cases hω : InRealizationSpace p.Lam ω
    · exact (hI.h2 ω hω).1
    · rw [state_eq_initial_of_not_mem hrun hω n]
      exact isAdmissibleHierarchy_empty p.S n

end IsotropicDrift.Construction.StructureInternal

end
