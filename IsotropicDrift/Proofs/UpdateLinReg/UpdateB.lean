/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateLinReg.LinBd
public import IsotropicDrift.Proofs.UpdateLinReg.Main
public import IsotropicDrift.Proofs.UpdateTrialClose.Residual
public import IsotropicDrift.Proofs.UpdateNonlinear.Main
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.StepRel

/-!
# Proposition `p.update`(b) (Section 4)

`update_b`: `e'_{n+1} = 0` almost everywhere on every selected hole that passes, with no open
hypothesis: the clauses of `l.patch` at every generation are supplied by `update_clauses_of_linbd`
(with `e.upd.linbd` = `linbd_of_run` and the regularity of the linear pair = `linreg_of_run`), and
`trialClose_update_b_of_data` concludes.
-/

public section

open MeasureTheory Filter Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Proposition `p.update`(b)** (Section 4): `e'_{n+1} = 0` a.e. on every selected hole that passes. -/
theorem update_b (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ D : Hole d,
        IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D →
        ∀ᵐ x ∂volume.restrict D.carrier,
          gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
            (run.upd n ω).dh x = 0 := by
  intro κ
  obtain ⟨C, -, hb⟩ := trialClose_update_b_of_data hd κ
  have h1 : BAt d _ := hb
  have h2 : BAt d _ := update_clauses_of_linbd hd (linbd_of_run hd) (linreg_of_run hd) κ
  refine BAt.mono (h1.and h2) ?_
  intro K E α S η ⟨h1, h2⟩ Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit run n hrun
    hIH hupd ω hω D hD
  obtain ⟨dat, hdat, hrho, hh, -, hreg, hnl⟩ :=
    h2 Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun hIH hupd ω hω
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hIH.h3 ω hω
  exact h1 Lam hLam hLamη kit hkit dat n (run.sigma n) _ (run.state n ω) ω (run.upd n ω)
    (hIH.h2 ω hω).1 hω hIH.h3_sigma
    (measurableSet_mask (RepairCtx.ofRun _ (good _ kit run) run ω) n)
    (hrun.state_representative n le_rfl ω) hρ hskew hH3 hdat hnl hreg (hupd ω hω).1 hrho hh D hD

end IsotropicDrift.Construction

end
