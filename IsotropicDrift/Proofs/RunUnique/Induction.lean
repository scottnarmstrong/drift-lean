/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RunUnique.AEEq
import IsotropicDrift.Proofs.RunUnique.Mask
import IsotropicDrift.Proofs.RunUnique.Events
import IsotropicDrift.Proofs.RunUnique.Install
import IsotropicDrift.Foundations.RunObligations.Reference

/-!
# The induction on the stage for two runs (Section 6)

At step `n` the good events, the mask, the labels, the pending family and the next reference
scalar are determined by the prefix. The update is determined by well-posedness of
`d.update` (Section 11) and the installation by uniqueness of `d.install` (Section 13). The
latter compares two installations for one history, while the two runs have histories which
agree only up to null sets of weak gradients. The statement here therefore takes, besides
the two well-posedness facts for one run, the transfer of an installation between such
histories at the stages `n ≥ 8`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Two runs agree on the realization space, when the first satisfies `𝒮(n)` for all `n`, its
updates and installations are unique, and installations pass to it from histories with equal
values and a.e. equal weak gradients (Section 6). -/
theorem run_unique_of_installTransfer (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
    {run run' : Run d} (hrun : IsRun p kit P X run) (hrun' : IsRun p kit P X run')
    (hind : ∀ n, InductionHypothesis p kit P X run n)
    (hupdate : ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∃ (upd : FieldPair d) (f : ℕ → PDE.Vec d → PDE.Vec d),
          UpdateRel p kit n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd f ∧
          ∀ (upd' : FieldPair d) (f' : ℕ → PDE.Vec d → PDE.Vec d),
            UpdateRel p kit n (run.sigma n)
              ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
              (run.state n ω) ω upd' f' →
            upd'.rho = upd.rho ∧ upd'.h = upd.h ∧
            upd'.drho =ᵐ[volume] upd.drho ∧
            (∀ i j, upd'.dh i j =ᵐ[volume] upd.dh i j) ∧
            ∀ ν ≤ nSub d, f' ν =ᵐ[volume] f ν)
    (hinstall : ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
      ∀ next next' : FieldPair d, c.InstallRel kit n next → c.InstallRel kit n next' →
        next.rho = next'.rho ∧ next.h = next'.h ∧
        next.drho =ᵐ[volume] next'.drho ∧
        ∀ i j, next.dh i j =ᵐ[volume] next'.dh i j)
    (htransfer : ∀ n : ℕ, 8 ≤ n → ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      ∀ c' : RepairCtx d, p = c'.p → ω = c'.ω → (run.state n ω).AEEq (c'.st n) →
        (run.upd n ω).AEEq (c'.upd n) →
        (RepairCtx.ofRun p (good p kit run) run ω).admitted n = c'.admitted n →
        ∀ next : FieldPair d, c'.InstallRel kit n next →
          (RepairCtx.ofRun p (good p kit run) run ω).InstallRel kit n next) :
    run.sigma = run'.sigma ∧ ∀ n ω, InRealizationSpace p.Lam ω →
      (run.state n ω).labels = (run'.state n ω).labels ∧
      (run.state n ω).pending = (run'.state n ω).pending ∧
      (run.state n ω).fields.rho = (run'.state n ω).fields.rho ∧
      (run.state n ω).fields.h = (run'.state n ω).fields.h ∧
      (run.state n ω).fields.drho =ᵐ[volume] (run'.state n ω).fields.drho ∧
      (∀ i j, (run.state n ω).fields.dh i j =ᵐ[volume] (run'.state n ω).fields.dh i j) ∧
      (run.upd n ω).rho = (run'.upd n ω).rho ∧
      (run.upd n ω).h = (run'.upd n ω).h ∧
      (run.upd n ω).drho =ᵐ[volume] (run'.upd n ω).drho ∧
      (∀ i j, (run.upd n ω).dh i j =ᵐ[volume] (run'.upd n ω).dh i j) := by
  -- the agreement of the two runs through stage `N`
  have main : ∀ N : ℕ,
      (∀ j ≤ N, run.sigma j = run'.sigma j) ∧
      (∀ j ≤ N, ∀ ω, (run.state j ω).AEEq (run'.state j ω)) ∧
      (∀ j < N, ∀ ω, (run.upd j ω).AEEq (run'.upd j ω)) ∧
      (∀ j < N, ∀ ω, ∀ ν < nSub d, run.subResid j ω ν =ᵐ[volume] run'.subResid j ω ν) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun j hj => ?_, fun j hj ω => ?_, fun j hj => (Nat.not_lt_zero j hj).elim,
        fun j hj => (Nat.not_lt_zero j hj).elim⟩
      · obtain rfl : j = 0 := Nat.le_zero.mp hj
        exact IsMeanReferenceScalar.unique hd hrun.sigma_zero hrun'.sigma_zero
      · obtain rfl : j = 0 := Nat.le_zero.mp hj
        rw [hrun.state_zero, hrun'.state_zero]
        exact State.AEEq.rfl _
    | succ n ih =>
      obtain ⟨hσ, hs, hu, hf⟩ := ih
      -- step `n` at one realization
      have step : ∀ ω, (run.state (n + 1) ω).AEEq (run'.state (n + 1) ω) ∧
          (run.upd n ω).AEEq (run'.upd n ω) ∧
          ∀ ν < nSub d, run.subResid n ω ν =ᵐ[volume] run'.subResid n ω ν := by
        intro ω
        by_cases hω : InRealizationSpace p.Lam ω
        swap
        · obtain ⟨h1, h2, h3⟩ := hrun.off n ω hω
          obtain ⟨h1', h2', h3'⟩ := hrun'.off n ω hω
          rw [h1, h1', h2, h2']
          exact ⟨State.AEEq.rfl _, FieldPair.AEEq.rfl _,
            fun ν _ => (h3 ν).trans (h3' ν).symm⟩
        have hgood := good_congr_ae p kit ω hσ (fun j hj => hs j hj ω)
          (fun j hj => hu j hj ω) (fun j hj => hf j hj ω)
        have hprefix : (RepairCtx.ofRun p (good p kit run) run ω).PrefixAEEq n
            (RepairCtx.ofRun p (good p kit run') run' ω) :=
          ⟨rfl, rfl, fun j hj => hs j hj ω,
            fun j hj => funext fun z => propext (hgood j hj z), fun j hj => hu j hj ω⟩
        obtain ⟨hU, hlab, hpend, hI⟩ := hrun.step n ω hω
        obtain ⟨hU', hlab', hpend', hI'⟩ := hrun'.step n ω hω
        obtain ⟨U, F, -, huniq⟩ := hupdate n (hrun.upTo n) (hind n) ω hω
        have hother : UpdateRel p kit n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω
            (run'.upd n ω) (run'.subResid n ω) := by
          rw [hσ n le_rfl, hprefix.mask_eq]
          exact UpdateRel.congr_state (hs n le_rfl ω).symm hU'
        obtain ⟨a1, a2, a3, a4, a5⟩ := huniq _ _ hU
        obtain ⟨b1, b2, b3, b4, b5⟩ := huniq _ _ hother
        have hupd : (run.upd n ω).AEEq (run'.upd n ω) :=
          ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm,
            fun i j => (a4 i j).trans (b4 i j).symm⟩
        have hadm := hprefix.admitted_eq hupd
        refine ⟨⟨?_, ?_, ?_⟩, hupd, fun ν hν => (a5 ν hν.le).trans (b5 ν hν.le).symm⟩
        · by_cases hn : n < 8
          · exact RepairCtx.installRel_aeEq_of_lt_eight _ kit hd hn hI
              (RepairCtx.installRel_of_aeEq_of_lt_eight _ _ kit hn hupd hI')
          · have hn8 : 8 ≤ n := by omega
            have hI'' := htransfer n hn8 ω hω
              (RepairCtx.ofRun p (good p kit run') run' ω) rfl rfl (hs n le_rfl ω) hupd
              hadm _ hI'
            obtain ⟨c1, c2, c3, c4⟩ := hinstall n hn8 (hrun.upTo n) (fun i _ => hind i)
              (fun ω hω => (hrun.step n ω hω).1) ω hω _ rfl _ _ hI hI''
            exact ⟨c1, c2, c3, c4⟩
        · rw [hlab, hlab', (hs n le_rfl ω).labels, hprefix.newLabels_eq hupd]
        · rw [hpend, hpend', hprefix.pendingNext_eq hupd]
      have hσnext : run.sigma (n + 1) = run'.sigma (n + 1) := by
        have h := hrun.sigma_succ n
        have h' := hrun'.sigma_succ n
        unfold IsStepReferenceScalar at h h'
        simp only [← hσ n le_rfl, ← fun ω => (hs n le_rfl (X ω)).cubeCoeff_eq p (X ω)
          (run.sigma n) (cube 0 (p.S.r (n + 1)))] at h'
        exact IsMeanReferenceScalar.unique hd h h'
      refine ⟨fun j hj => ?_, fun j hj ω => ?_, fun j hj ω => ?_, fun j hj ω => ?_⟩
      · rcases Nat.le_succ_iff.mp hj with hj | rfl
        · exact hσ j hj
        · exact hσnext
      · rcases Nat.le_succ_iff.mp hj with hj | rfl
        · exact hs j hj ω
        · exact (step ω).1
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hu j hj ω
        · exact (step ω).2.1
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hf j hj ω
        · exact (step ω).2.2
  refine ⟨funext fun n => (main n).1 n le_rfl, fun n ω _ => ?_⟩
  have hs := (main n).2.1 n le_rfl ω
  have hu := (main (n + 1)).2.2.1 n n.lt_succ_self ω
  exact ⟨hs.labels, hs.pending, hs.fields.rho, hs.fields.h, hs.fields.drho, hs.fields.dh,
    hu.rho, hu.h, hu.drho, hu.dh⟩

end IsotropicDrift.Construction

end
