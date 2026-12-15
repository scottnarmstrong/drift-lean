/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.RecordsBuild.Lift
import IsotropicDrift.Proofs.RecordsBuild.Incidence
import IsotropicDrift.Proofs.RecordsBuild.Stages
import IsotropicDrift.Proofs.RepairConseq.Scales

/-!
# Complete incidence (`p.records`, proof Section 13)

*Since distinct holes are disjoint and each lies in its screen, a hole of `ℋ_i` meeting `I_i(B)`
is incident to `B` and lies in `I_i(B)`.* The statement is over `RepairCtx.ofRun` with the
hypotheses of `records_and_sealing`, for the stages `i ≤ n + 1`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Complete incidence** (Section 13). -/
theorem complete_incidence (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ i ≤ n + 1, ∀ B : Set (PDE.Vec d), ∀ D ∈ c.holes i,
          (D.carrier ∩ c.regionAt i B).Nonempty →
            (eBall D.rootCenter (1.85 * D.rootRadius) ∩ B).Nonempty ∧
              D.carrier ⊆ c.regionAt i B := by
  refine recordsBuild_forConstructionsK_of_forParameters
    (Q := fun p : ConstructionParams d => NewGenFact p ∧
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
        (∀ D ∈ holeSet H, ∀ D' ∈ holeSet H, (D.carrier ∩ D'.carrier).Nonempty → D = D') ∧
        ∀ D ∈ holeSet H, D.carrier ⊆ eBall D.rootCenter (1.85 * D.rootRadius))
    (forParameters_imp₂ forParameters_newGenFact (holes_disjoint_screen hd).toParameters
      fun _ => And.intro) _ ?_
  · intro p kit Ω _ P X ⟨hnew, hgeo⟩ run n hrun hI ω hω c hc i hi B D hD hmeet
    subst hc
    have hadm := (stage_admissible hrun hI hnew hω i hi).1
    obtain ⟨hdisj, hsub⟩ := hgeo i _ hadm
    exact hole_incident_of_meets_region hdisj hsub hD hmeet

end IsotropicDrift.Construction

end
