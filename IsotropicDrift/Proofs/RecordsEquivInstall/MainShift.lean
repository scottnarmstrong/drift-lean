/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivInstall.CoreShift
public import IsotropicDrift.Proofs.RecordsEquivariant.ShiftOutputs
public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Cover.Stationary

/-!
# `p.records`(v), translations, from the data of the step (Section 13)

The two conjuncts of `records_equivariant`, for a run through stage `n + 1`, from: the translation
covariance of the updated pairs of the steps `h ≤ n` (`p.update`(a)), the admissibility of the
sweep data of the groups at step `n` (`installation_sweep_input`, `repair_cutoffs_sweep`) and the
uniqueness of the installation (`install_unique`).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.UpdateCovariance

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem recinst_shift_shift_neg (ω : Realization d) (z : Fin d → ℤ) :
    (ω.shift z).shift (-z) = ω := by
  have hlp : latticePoint (-z) = -latticePoint z := by
    funext i
    change (((-z) i : ℤ) : ℝ) = -((z i : ℤ) : ℝ)
    rw [Pi.neg_apply, Int.cast_neg]
  have h (x : Vec d) : x + latticePoint (-z) + latticePoint z = x := by
    rw [hlp, neg_add_cancel_right]
  obtain ⟨a, b⟩ := ω
  change (⟨shiftField (-z) (shiftField z a), fun m => shiftField (-z) (shiftField z (b m))⟩ :
    Realization d) = ⟨a, b⟩
  congr 1
  · funext x
    simp only [shiftField, h]
  · funext m x
    simp only [shiftField, h]

theorem recinst_not_inSpace_shift {Lam : ℝ} {ω : Realization d} (h : ¬ InRealizationSpace Lam ω)
    (z : Fin d → ℤ) : ¬ InRealizationSpace Lam (ω.shift z) := fun h' => by
  have := IsotropicDrift.Cover.inRealizationSpace_shift h' (-z)
  rw [recinst_shift_shift_neg] at this
  exact h this

/-- **`p.records`(v), translations** from the data of the step `n` (Section 13). -/
theorem recequiv_shift_main (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    {κ : KitConstants d} (hstand : κ.Standing p) (hkit : SweepSpec κ p kit.sweepQ kit.sweepTheta)
    (hrun : IsRunUpTo p kit P X run (n + 1))
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i)
    (hcov : ∀ h ≤ n, ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
      (run.upd h (ω.shift z)).rho = shiftField z (run.upd h ω).rho ∧
        (run.upd h (ω.shift z)).h = shiftField z (run.upd h ω).h)
    (hpair : ∀ ω : Realization d, InRealizationSpace p.Lam ω → 8 ≤ n →
      ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        IsIncreasingPairBalls p n (c.instUs n) (c.instVs n))
    (hS : ∀ ω : Realization d, InRealizationSpace p.Lam ω → 8 ≤ n →
      ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ γ ∈ c.admitted n, ∀ w, c.IsWitness n γ w →
          SweepInput (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
            (SweepDomain.inward (1.8 * γ.radius))
            (activeUnion (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
              (SweepDomain.inward (1.8 * γ.radius)) (c.current n γ w)) (c.current n γ w))
    (hU : ∀ ω : Realization d, InRealizationSpace p.Lam ω → 8 ≤ n →
      ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ f f' : FieldPair d, c.InstallRel kit n f → c.InstallRel kit n f' →
          f.rho = f'.rho ∧ f.h = f'.h) :
    IsShiftCovariantState (run.state (n + 1)) ∧
      ∀ (ω : Realization d) (z : Fin d → ℤ),
        InRealizationSpace p.Lam ω → InRealizationSpace p.Lam (ω.shift z) →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let cz := RepairCtx.ofRun p (good p kit run) run (ω.shift z)
        let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
        cz.newLabels n = (output.shift z).labels ∧ cz.pendingNext n = (output.shift z).pending ∧
        ∀ next next' : FieldPair d, c.InstallRel kit n next → cz.InstallRel kit n next' →
          (next'.rho =ᵐ[volume] (next.shift z).rho) ∧
          (next'.h =ᵐ[volume] (next.shift z).h) := by
  have hd1 : 1 ≤ d := by omega
  have second : ∀ (ω : Realization d) (z : Fin d → ℤ),
      InRealizationSpace p.Lam ω → InRealizationSpace p.Lam (ω.shift z) →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let cz := RepairCtx.ofRun p (good p kit run) run (ω.shift z)
        let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
        cz.newLabels n = (output.shift z).labels ∧ cz.pendingNext n = (output.shift z).pending ∧
        ∀ next next' : FieldPair d, c.InstallRel kit n next → cz.InstallRel kit n next' →
          (next'.rho =ᵐ[volume] (next.shift z).rho) ∧
          (next'.h =ᵐ[volume] (next.shift z).h) := by
    intro ω z hω hωz c cz output
    have hupd : ∀ h ≤ n, (run.upd h (ω.shift z)).rho = shiftField z (run.upd h ω).rho ∧
        (run.upd h (ω.shift z)).h = shiftField z (run.upd h ω).h := fun h hh => hcov h hh z ω hω
    obtain ⟨hl, hp⟩ : cz.newLabels n = (output.shift z).labels ∧
        cz.pendingNext n = (output.shift z).pending :=
      records_shift_labels_pending hd1 hrun hI hω z hupd
    refine ⟨hl, hp, ?_⟩
    intro next next' h h'
    by_cases hn8 : n < 8
    · exact installRel_shift_lt_eight hd hn8 z (hrun.upd_representative n (by omega) ω)
        (hrun.upd_representative n (by omega) (ω.shift z)) (hcov n le_rfl z ω hω).1
        (hcov n le_rfl z ω hω).2 h h'
    · have hn : 8 ≤ n := by omega
      have hm := instMoved_shift hd1 hrun hI hω z hupd
      exact installRel_shift_ge_eight hd hm hstand hkit (hpair ω hω hn _ rfl)
        (hpair _ hωz hn _ rfl) (hS ω hω hn _ rfl) (hS _ hωz hn _ rfl) (hU _ hωz hn _ rfl) h h'
  refine ⟨?_, second⟩
  intro z ω
  by_cases hω : InRealizationSpace p.Lam ω
  · have hωz := IsotropicDrift.Cover.inRealizationSpace_shift hω z
    obtain ⟨-, hlab, hpend, hinst⟩ := hrun.step n (Nat.lt_succ_self n) ω hω
    obtain ⟨-, hlab', hpend', hinst'⟩ := hrun.step n (Nat.lt_succ_self n) (ω.shift z) hωz
    obtain ⟨hl, hp, hf⟩ := second ω z hω hωz
    have hq := hf _ _ hinst hinst'
    have hrepz := (hrun.state_representative (n + 1) le_rfl ω).shift z
    obtain ⟨e1, e2, -, -⟩ := (hrun.state_representative (n + 1) le_rfl (ω.shift z)).eq_of_ae_eq
      hrepz hd hq.1 hq.2
    have hs := (hI n le_rfl).h1_state.2.1 z ω
    refine ⟨e1, e2, ?_, ?_⟩
    · change (run.state (n + 1) (ω.shift z)).labels =
        Label.translate (-latticePoint z) '' (run.state (n + 1) ω).labels
      rw [hlab', hlab, image_union, hs.2.2.1]
      exact congrArg _ hl
    · change (run.state (n + 1) (ω.shift z)).pending =
        PendingEntry.mapCenters (· - latticePoint z) '' (run.state (n + 1) ω).pending
      rw [hpend', hpend]
      exact hp
  · have hωz := recinst_not_inSpace_shift hω z
    obtain ⟨h1, -, -⟩ := hrun.off n (Nat.lt_succ_self n) ω hω
    obtain ⟨h2, -, -⟩ := hrun.off n (Nat.lt_succ_self n) (ω.shift z) hωz
    rw [h1, h2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext x
      rfl
    · funext x
      rfl
    · simp [State.initial, State.shift]
    · simp [State.initial, State.shift]

end IsotropicDrift.Construction

end
