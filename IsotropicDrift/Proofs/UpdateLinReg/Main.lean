/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateLinReg.Core
public import IsotropicDrift.Proofs.UpdateLinReg.Mask
public import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
public import IsotropicDrift.Proofs.UpdateTrialClose.Premises
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.StepRel

/-!
# `h_linreg` for the runs of the construction (Section 11)

The hypothesis `h_linreg` of `update_a_bounds_of_linbd` and `update_clauses_of_linbd`: for every run,
stage and update data, the linear pair of `d.update` is `NlW1` (`W^{1,2d}_loc`, locally bounded).
The premises of `linreg_core` (kit specifications, `L^{2d}` of the trial currents,
`LinPatchClauses`) come from `trialClose_update_premises`, which applies `l.patch`(a).
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- **`h_linreg`** (Section 11): the linear pair is in `W^{1,2d}_loc`, for every update datum. -/
theorem linreg_of_run (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ dat : UpdateData d,
        IsUpdateData p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
        (∃ Dρ : PDE.Vec d → PDE.Vec d, NlW1 (rhoLin p dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω) Dρ) ∧
        ∀ i j : Fin d, ∃ Dh : PDE.Vec d → PDE.Vec d, NlW1 (fun x => hLin p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω x i j) Dh := by
  intro κ
  obtain ⟨C, -, hprem⟩ := trialClose_update_premises hd κ
  have hcore := BAt.of_hierarchy (linreg_core hd)
  have hprem' : BAt d _ := hprem
  refine BAt.mono (BAt.and hprem' hcore) ?_
  intro K E α S η ⟨h1, h2⟩ Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit run n
    hrun hIH ω hω dat hdat
  have hp := h1 Lam hLam hLamη kit hkit dat n (run.sigma n)
    ((RepairCtx.ofRun ⟨K, E, α, S, η, Lam⟩ (good ⟨K, E, α, S, η, Lam⟩ kit run) run ω).mask n)
    (run.state n ω) ω (hIH.h2 ω hω).1 hω hIH.h3_sigma
    (measurableSet_mask _ n) (hrun.state_representative n le_rfl ω)
    (hIH.h3 ω hω).2.2.1 (hIH.h3 ω hω).2.2.2.1 (hIH.h3 ω hω).2.2.2.2 hdat
  exact h2 κ E η Lam kit dat n (run.sigma n) _ (run.state n ω) ω hp.1 hp.2.1 hp.2.2.1
    (hIH.h2 ω hω).1 hdat hp.2.2.2.1 (hrun.state_representative n le_rfl ω) hp.2.2.2.2

end IsotropicDrift.Construction

end
