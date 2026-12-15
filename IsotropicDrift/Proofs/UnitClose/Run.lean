/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LocalRules
import IsotropicDrift.Proofs.InstallUnique.Conditional
import IsotropicDrift.Proofs.RunExists.Main
import IsotropicDrift.Proofs.RunUnique.Conditional
import IsotropicDrift.Proofs.SweepInstall.CutoffsSweep
import IsotropicDrift.Proofs.SweepInstall.Input
import IsotropicDrift.Proofs.UnitClose.Unit

/-!
# Installation and run uniqueness from `p.update`(a)

`unit_trace_solution_of_update_a` removes the statement `unit_trace_solution` from the hypotheses of
`install_unique_of_inputs`, `run_unique_of_inputs_and_sweep` and `exists_run_of_inputs`;
`installation_sweep_input` and `repair_cutoffs_sweep` are library and unconditional.

* `install_unique_of_update_a`: hypothesis `update_a` only.
* `run_unique_of_update_a`: hypotheses `update_a`, `update_exists_unique` and `induction`
  (`IsRun` does not contain the induction hypothesis, so `t.induction` is needed for every `n`).
* `exists_run_of_update_a`: hypotheses `update_a`, `update_exists_unique`, `induction_succ`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `install_unique` (Section 6, Section 13) from `update_a` (statement text). -/
theorem install_unique_of_update_a (hd : 3 ≤ d)
    (h_update_a :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) ∧
        (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
          (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
          (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
        (∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
            (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
            (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h) ∧
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          let χ : PDE.Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x
          let jj' : PDE.Vec d → PDE.Mat d := fun x =>
            (run.upd n ω).h x - χ x • (run.state n ω).fields.h x
          IsW1pLocWithGrad (2 * d : ℕ) (run.upd n ω).rho (run.upd n ω).drho ∧
          (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.upd n ω).h x i j)
            ((run.upd n ω).dh i j)) ∧
          (∀ x, IsSkew ((run.upd n ω).h x)) ∧
          (∀ x, 0 < χ x) ∧
          (∃ A B : ℝ, (∀ x, |χ x - 1| ≤ A) ∧
            (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels → OpNormLe (jj' x) B) ∧
            A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
            OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
              (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
                |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff))) :
    ForConstructionsK (d := d) fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ next next' : FieldPair d, c.InstallRel kit n next → c.InstallRel kit n next' →
          next.rho = next'.rho ∧ next.h = next'.h ∧
          next.drho =ᵐ[volume] next'.drho ∧
          ∀ i j, next.dh i j =ᵐ[volume] next'.dh i j := by
  exact install_unique_of_inputs hd (unit_trace_solution_of_update_a hd h_update_a)
    (installation_sweep_input hd)

/-- `run_unique` (Section 6) from `update_a`, `update_exists_unique` and `induction` (statement text). -/
theorem run_unique_of_update_a (hd : 3 ≤ d)
    (h_update_a :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) ∧
        (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
          (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
          (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
        (∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
            (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
            (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h) ∧
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          let χ : PDE.Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x
          let jj' : PDE.Vec d → PDE.Mat d := fun x =>
            (run.upd n ω).h x - χ x • (run.state n ω).fields.h x
          IsW1pLocWithGrad (2 * d : ℕ) (run.upd n ω).rho (run.upd n ω).drho ∧
          (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.upd n ω).h x i j)
            ((run.upd n ω).dh i j)) ∧
          (∀ x, IsSkew ((run.upd n ω).h x)) ∧
          (∀ x, 0 < χ x) ∧
          (∃ A B : ℝ, (∀ x, |χ x - 1| ≤ A) ∧
            (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels → OpNormLe (jj' x) B) ∧
            A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
            OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
              (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
                |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)))
    (h_update_exists_unique :
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∃ (upd : FieldPair d) (f : ℕ → PDE.Vec d → PDE.Vec d),
            UpdateRel p kit n (run.sigma n)
              ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd f ∧
            ∀ (upd' : FieldPair d) (f' : ℕ → PDE.Vec d → PDE.Vec d),
              UpdateRel p kit n (run.sigma n)
                ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd' f' →
              upd'.rho = upd.rho ∧ upd'.h = upd.h ∧
              upd'.drho =ᵐ[volume] upd.drho ∧
              (∀ i j, upd'.dh i j =ᵐ[volume] upd.dh i j) ∧
              ∀ ν ≤ nSub d, f' ν =ᵐ[volume] f ν)
    (h_induction :
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        IsRun p kit P X run →
        ∀ n, InductionHypothesis p kit P X run n) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run run' : Run d,
      IsRun p kit P X run → IsRun p kit P X run' →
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
  exact run_unique_of_inputs_and_sweep hd h_update_exists_unique
    (install_unique_of_update_a hd h_update_a) h_induction (installation_sweep_input hd)
    repair_cutoffs_sweep

/-- `exists_run` (Section 6) from `update_a`, `update_exists_unique` and `induction_succ` (statement text). -/
theorem exists_run_of_update_a (hd : 3 ≤ d)
    (h_update_a :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) ∧
        (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
          (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
          (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
        (∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
            (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
            (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h) ∧
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          let χ : PDE.Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x
          let jj' : PDE.Vec d → PDE.Mat d := fun x =>
            (run.upd n ω).h x - χ x • (run.state n ω).fields.h x
          IsW1pLocWithGrad (2 * d : ℕ) (run.upd n ω).rho (run.upd n ω).drho ∧
          (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.upd n ω).h x i j)
            ((run.upd n ω).dh i j)) ∧
          (∀ x, IsSkew ((run.upd n ω).h x)) ∧
          (∀ x, 0 < χ x) ∧
          (∃ A B : ℝ, (∀ x, |χ x - 1| ≤ A) ∧
            (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels → OpNormLe (jj' x) B) ∧
            A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
            OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
              (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
                |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)))
    (h_update_exists_unique :
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∃ (upd : FieldPair d) (f : ℕ → PDE.Vec d → PDE.Vec d),
            UpdateRel p kit n (run.sigma n)
              ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd f ∧
            ∀ (upd' : FieldPair d) (f' : ℕ → PDE.Vec d → PDE.Vec d),
              UpdateRel p kit n (run.sigma n)
                ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd' f' →
              upd'.rho = upd.rho ∧ upd'.h = upd.h ∧
              upd'.drho =ᵐ[volume] upd.drho ∧
              (∀ i j, upd'.dh i j =ᵐ[volume] upd.dh i j) ∧
              ∀ ν ≤ nSub d, f' ν =ᵐ[volume] f ν)
    (h_induction_succ :
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        InductionHypothesis p kit P X run (n + 1)) :
    ForConstructionsK (d := d) fun p kit _ _ P X =>
      ∃ run : Run d, IsRun p kit P X run := by
  exact exists_run_of_inputs hd h_update_exists_unique h_induction_succ
    (unit_trace_solution_of_update_a hd h_update_a) (installation_sweep_input hd)
    repair_cutoffs_sweep

end IsotropicDrift.Construction

end
