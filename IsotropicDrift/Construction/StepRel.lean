/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.UpdateRel

/-!
# One step of the construction at one realization (Section 13, Section 3)

`stepRel` consists of the update relation of `d.update` for
`run.upd n` and `run.subResid n` (with the mask `𝒫_n^-`), then the new labels, the pending family
and the installed fields. The good events enter as a parameter (they are defined from the run in
`Events.lean`); step `n` reads only those of dates `≤ n`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The history of the step `n` of `run` at the realization `ω`, under the good events `good`. -/
def RepairCtx.ofRun (p : ConstructionParams d)
    (good : ℕ → (Fin d → ℤ) → Realization d → Prop) (run : Run d) (ω : Realization d) :
    RepairCtx d :=
  ⟨p, ω, fun h w => good h w ω, fun k => run.state k ω, fun k => run.upd k ω⟩

/-- The update part of step `n` (Section 11, Section 13), before admission and installation. -/
def updateStepRel (p : ConstructionParams d) (kit : Kit d)
    (good : ℕ → (Fin d → ℤ) → Realization d → Prop) (run : Run d) (n : ℕ)
    (ω : Realization d) : Prop :=
  UpdateRel p kit n (run.sigma n) ((RepairCtx.ofRun p good run ω).mask n) (run.state n ω) ω
      (run.upd n ω) (run.subResid n ω)

/-- **Step `n` at one realization** (Section 13; replaces `Placeholders.stepRel`): the update
relation of `d.update` for `run.upd n` and `run.subResid n` (with the reference scalar `σ_n` and
the mask `𝒫_n^-`), then the new labels `ℋ_t = ℋ_n ∪ (candidates of the admitted groups)`, the
pending family `𝒫_t`, and the installed fields. -/
def stepRel (p : ConstructionParams d) (kit : Kit d)
    (good : ℕ → (Fin d → ℤ) → Realization d → Prop) (run : Run d) (n : ℕ)
    (ω : Realization d) : Prop :=
  updateStepRel p kit good run n ω ∧
    (run.state (n + 1) ω).labels =
      (run.state n ω).labels ∪ (RepairCtx.ofRun p good run ω).newLabels n ∧
    (run.state (n + 1) ω).pending = (RepairCtx.ofRun p good run ω).pendingNext n ∧
    (RepairCtx.ofRun p good run ω).InstallRel kit n (run.state (n + 1) ω).fields

end IsotropicDrift.Construction

end
