/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.Moves
public import IsotropicDrift.Construction.StepRel
public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.RunObligations.HoleCovariance

/-!
# The history of a translated or permuted realization is the moved history (`p.records`(v), Section 13)

Under the induction hypothesis through stage `n`, the history of step `n` at `ω(· + z)` (resp. `ω^R`)
is the history at `ω` moved by the translation (resp. signed permutation), except for the
incoming residual of the updates, whose covariance is a hypothesis (`p.update`(a)).
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Under `𝒮(h)` the labels of a realization in the space have generation at most `h`. -/
theorem generation_le_of_induction {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {h : ℕ}
    (hI : InductionHypothesis p kit P X run h) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) : ∀ β ∈ (run.state h ω).labels, β.generation ≤ h :=
  fun β hβ => ((hI.h2 ω hω).1.1.1 β hβ).2.2

theorem moveHole_holes (p : ConstructionParams d) (M : Motion d) (H : Set (Label d)) (n : ℕ)
    (hn : ∀ β ∈ H, β.generation ≤ n) :
    holes p (mapLabel M.e '' H) = M.moveHole '' holes p H :=
  holeSet_image M.e M.dist_eq H n hn

theorem movedThrough_shift {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (z : Fin d → ℤ)
    (hnorm : ∀ h ≤ n, RepairCtx.NormMoved (Motion.shift z) (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run (ω.shift z)) h) :
    (RepairCtx.ofRun p (good p kit run) run ω).MovedThrough (Motion.shift z) (fun y => y - z)
      (RepairCtx.ofRun p (good p kit run) run (ω.shift z)) n := by
  refine ⟨rfl, latticeMap_shift z, fun h hh => ?_, fun h hh => generation_le_of_induction (hI h hh) hω,
    hnorm⟩
  have hS := (hI h hh).h1_state.2.1 z ω
  have hlab : (run.state h (ω.shift z)).labels = mapLabel (Motion.shift z).e '' (run.state h ω).labels :=
    hS.2.2.1
  refine ⟨?_, ?_, hlab, ?_, ?_⟩
  · change holes p (run.state h (ω.shift z)).labels = _
    rw [hlab]
    exact moveHole_holes p _ _ h (generation_le_of_induction (hI h hh) hω)
  · change (run.state h (ω.shift z)).pending = _
    rw [hS.2.2.2]
    refine congrArg (· '' (run.state h ω).pending) (funext fun e => ?_)
    rw [Motion.movePending_eq_mapCenters]
    simp only [sub_eq_add_neg]
    rfl
  · intro x
    change (run.state h (ω.shift z)).fields.rho (x + -latticePoint z) = (run.state h ω).fields.rho x
    rw [hS.1]
    change (run.state h ω).fields.rho (x + -latticePoint z + latticePoint z) = _
    rw [neg_add_cancel_right]
  · intro w
    change good p kit run h (w - z) (ω.shift z) ↔ good p kit run h w ω
    rw [(hI h hh).h1_events.2.1 z (w - z) ω, sub_add_cancel]

theorem matVecMul_transpose_self {R : PDE.Mat d} (hR : Homogenization.IsSignedPermutationMatrix R)
    (x : PDE.Vec d) : PDE.matVecMul R (PDE.matVecMul R.transpose x) = x := by
  change R.mulVec (R.transpose.mulVec x) = x
  rw [Matrix.mulVec_mulVec, show R * R.transpose = 1 from hR.mul_transpose_self, Matrix.one_mulVec]

theorem movedThrough_perm {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (R : PDE.Mat d)
    (hR : Homogenization.IsSignedPermutationMatrix R)
    (hnorm : ∀ h ≤ n, RepairCtx.NormMoved (Motion.perm R hR)
      (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run (ω.perm R)) h) :
    (RepairCtx.ofRun p (good p kit run) run ω).MovedThrough (Motion.perm R hR) (permLattice R hR)
      (RepairCtx.ofRun p (good p kit run) run (ω.perm R)) n := by
  refine ⟨rfl, latticeMap_perm R hR, fun h hh => ?_,
    fun h hh => generation_le_of_induction (hI h hh) hω, hnorm⟩
  have hS := (hI h hh).h1_state.2.2 R hR ω
  have hlab : (run.state h (ω.perm R)).labels =
      mapLabel (Motion.perm R hR).e '' (run.state h ω).labels := hS.2.2.1
  refine ⟨?_, ?_, hlab, ?_, ?_⟩
  · change holes p (run.state h (ω.perm R)).labels = _
    rw [hlab]
    exact moveHole_holes p _ _ h (generation_le_of_induction (hI h hh) hω)
  · change (run.state h (ω.perm R)).pending = _
    rw [hS.2.2.2]
    refine congrArg (· '' (run.state h ω).pending) (funext fun e => ?_)
    rw [Motion.movePending_eq_mapCenters]
    rfl
  · intro x
    change (run.state h (ω.perm R)).fields.rho ((Motion.perm R hR).e x) = (run.state h ω).fields.rho x
    rw [hS.1]
    change (run.state h ω).fields.rho (PDE.matVecMul R (PDE.matVecMul R.transpose x)) = _
    rw [matVecMul_transpose_self hR]
  · intro w
    change good p kit run h (permLattice R hR w) (ω.perm R) ↔ good p kit run h w ω
    refine (hI h hh).h1_events.2.2 R hR (permLattice R hR w) w ?_ ω
    rw [show latticePoint (permLattice R hR w) = PDE.matVecMul R.transpose (latticePoint w) from
      (latticeMap_perm R hR).point w, matVecMul_transpose_self hR]

/-- **`p.records`(v), translations: new labels and pending family** (Section 13). -/
theorem shift_outputs {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (z : Fin d → ℤ)
    (hnorm : ∀ h ≤ n, RepairCtx.NormMoved (Motion.shift z) (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run (ω.shift z)) h) :
    let c := RepairCtx.ofRun p (good p kit run) run ω
    let cz := RepairCtx.ofRun p (good p kit run) run (ω.shift z)
    let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
    cz.newLabels n = (output.shift z).labels ∧ cz.pendingNext n = (output.shift z).pending := by
  intro c cz output
  have h := movedThrough_shift hI hω z hnorm
  refine ⟨RepairCtx.newLabels_move h, ?_⟩
  rw [RepairCtx.pendingNext_move h]
  change _ = PendingEntry.mapCenters (· - latticePoint z) '' c.pendingNext n
  refine congrArg (· '' c.pendingNext n) (funext fun e => ?_)
  rw [Motion.movePending_eq_mapCenters]
  simp only [sub_eq_add_neg]
  rfl

/-- **`p.records`(v), signed permutations: new labels and pending family** (Section 13). -/
theorem perm_outputs {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (R : PDE.Mat d)
    (hR : Homogenization.IsSignedPermutationMatrix R)
    (hnorm : ∀ h ≤ n, RepairCtx.NormMoved (Motion.perm R hR)
      (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run (ω.perm R)) h) :
    let c := RepairCtx.ofRun p (good p kit run) run ω
    let cR := RepairCtx.ofRun p (good p kit run) run (ω.perm R)
    let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
    cR.newLabels n = (output.perm R).labels ∧ cR.pendingNext n = (output.perm R).pending := by
  intro c cR output
  have h := movedThrough_perm hI hω R hR hnorm
  refine ⟨RepairCtx.newLabels_move h, ?_⟩
  rw [RepairCtx.pendingNext_move h]
  rfl

end IsotropicDrift.Construction

end
