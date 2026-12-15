/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.UpdShift

/-!
# `p.records`(v), translations: the new labels and the pending family (Section 13)

The first two printed clauses of the second conjunct of `records_equivariant`. The updated pairs of
the steps `h ≤ n` at `ω(· + z)` and at `ω` are related by `p.update`(a) (their values; the weak
gradients are then determined a.e.), written out as a hypothesis.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The new labels and the pending family at `ω(· + z)` are the translates of those at `ω`. -/
theorem records_shift_labels_pending (hd : 1 ≤ d) {p : ConstructionParams d} {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d}
    {n : ℕ} (hrun : IsRunUpTo p kit P X run (n + 1))
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (z : Fin d → ℤ)
    (hupd : ∀ h ≤ n,
      (run.upd h (ω.shift z)).rho = shiftField z (run.upd h ω).rho ∧
        (run.upd h (ω.shift z)).h = shiftField z (run.upd h ω).h) :
    let c := RepairCtx.ofRun p (good p kit run) run ω
    let cz := RepairCtx.ofRun p (good p kit run) run (ω.shift z)
    let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
    cz.newLabels n = (output.shift z).labels ∧ cz.pendingNext n = (output.shift z).pending :=
  shift_outputs hI hω z fun h hh =>
    normMoved_shift hd z h (hrun.upd_representative h (by omega) ω)
      (hrun.upd_representative h (by omega) (ω.shift z)) (hupd h hh).1 (hupd h hh).2

end IsotropicDrift.Construction

end
