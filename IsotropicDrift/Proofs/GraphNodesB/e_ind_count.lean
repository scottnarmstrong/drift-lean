/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.Final.Induction
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# Graph node `e.ind.count`

Section 3: the induction propagates the label count "at most
`5 (20 + N_{j+3})` centers of generation `j` per cube of side `r_j`".

The count is `Construction.LabelCountFive`.  A run exists (`Construction.exists_run`) and along
every run the labels of every stage satisfy it (clause (H2) of `Construction.induction`).
-/

public section

open MeasureTheory

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction

variable {d : ℕ}

/-- **`e.ind.count`** (Section 3): there is a run of the construction, and along
every run, at every stage and every realization, there are at most `5 (20 + N_{j+3})` centers of
generation `j` per cube of side `r_j`. -/
theorem graphNodeB_e_ind_count (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X =>
      (∃ run : Run d, IsRun p kit P X run) ∧
        ∀ run : Run d, IsRun p kit P X run →
          ∀ (n : ℕ) (ω : Realization d), InRealizationSpace p.Lam ω →
            LabelCountFive p.S (run.state n ω).labels := by
  refine ((exists_run hd).and (Construction.induction hd)).mono ?_
  intro p kit Ω _ P X h
  exact ⟨h.1, fun run hrun n ω hω => ((h.2 run hrun n).h2 ω hω).2⟩

end IsotropicDrift.GraphNodesB

end
