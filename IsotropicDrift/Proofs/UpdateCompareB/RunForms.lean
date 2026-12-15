/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompareB.ObstacleForms
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Events
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.UpdateCleanCell.Prefix
import IsotropicDrift.Proofs.UpdateCleanCell.Coefficient
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.RecordsBuild.Lift

/-!
# Facts on the state of a run used by the comparison estimate (Section 11)

Under the construction prefix, for a run through stage `n` with the induction hypothesis, and a
realization in the realization space:

* `cmpb_coeff_close`: `|a_n - Id| ≤ 2 c_eff` a.e. on `U ∖ B_{1.60}[ℋ_n]` for every measurable `U`
  (from `(H3)` and `𝒰_n ⊆ B_{1.51}[ℋ_n]`); the hypothesis `hclose` of `s2b_e_upd_local`;
* `cmpb_obstacle_forms_run`: the inclusions of `cmpb_obstacle_forms` for the state `𝒮(n)`.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompareB

variable {d : ℕ}

/-- **Closeness of `a_n` to `Id` off `B_{1.60}[ℋ_n]`** (Section 11), for the state of a run. -/
theorem cmpb_coeff_close (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ (run : Run d) (n : ℕ), IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n → ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      ∀ U : Set (Vec d), MeasurableSet U →
      ∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 (run.state n ω).labels),
        OpNormLe ((run.state n ω).coeff ω x - 1) (2 * p.K.cEff) := by
  refine ForConstructionsK.mono
    (forConstructionsK_of_forParameters (UpdateCleanCell.forParameters_cleanCellParams hd)) ?_
  intro p kit Ω _ P X hC run n hrun hind ω hω U hU
  obtain ⟨hΛ1, hΛ, -, -, hgeom⟩ := hC
  obtain ⟨hadm, -⟩ := hind.h2 ω hω
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hind.h3 ω hω
  obtain ⟨hrem, -⟩ := hgeom n _ hadm
  have hrem60 : removedSet p n (run.state n ω).labels ⊆ ballUnion 1.60 (run.state n ω).labels := by
    refine hrem.trans fun x hx => ?_
    obtain ⟨β, hβ, hxβ⟩ := Set.mem_iUnion₂.mp hx
    have hr := (hadm.1.1 β hβ).1
    refine Set.mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    change vecEuclideanNorm (x - β.center) < 1.60 * β.radius
    change vecEuclideanNorm (x - β.center) < 1.51 * β.radius at hxβ
    linarith only [hxβ, hr]
  exact UpdateCleanCell.coeff_close_ae (by omega) hω hΛ1 hΛ hρ hskew hH3 hrem60 hU

/-- **The obstacle inclusions for the state of a run** (`cmpb_obstacle_forms`). -/
theorem cmpb_obstacle_forms_run (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ (run : Run d) (n : ℕ), IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n → ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      let st := run.state n ω
      oldObstacle p st.labels ⊆ closure (oldObstacle p st.labels) ∧
      closure (oldObstacle p st.labels) ⊆ fillBalls st.labels 3.20 ∧
      oldObstacle p st.labels ⊆ holeUnion p st ∧
      holeUnion p st ⊆ fillBalls st.labels 3.20 ∧
      ballUnion 1.60 st.labels ⊆ oldObstacle p st.labels ∧
      ballUnion 1.60 st.labels ⊆ holeUnion p st ∧
      ballUnion 1.60 st.labels ⊆ fillBalls st.labels 3.20 ∧
      removedSet p n st.labels ⊆ ballUnion 1.51 st.labels ∧
      ballUnion 1.51 st.labels ⊆ holeUnion p st ∧
      removedSet p n st.labels ⊆ holeUnion p st := by
  refine ForConstructionsK.mono
    (forConstructionsK_of_forParameters (ForHierarchyScales.toParameters (cmpb_obstacle_forms hd)))
    ?_
  intro p kit Ω _ P X h run n hrun hind ω hω
  obtain ⟨hadm, -⟩ := hind.h2 ω hω
  exact h p.E p.η p.Lam n (run.state n ω) hadm

end IsotropicDrift.UpdateCompareB

end
