/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Frozen.Defs.ShiftField
public import IsotropicDrift.Proofs.RunExists.Agree
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.InstallUnique.Conditional
import IsotropicDrift.Proofs.RunExists.Extend
import IsotropicDrift.Proofs.RunExists.StageReference
import IsotropicDrift.Proofs.SweepInstall.CutoffsSweep
import IsotropicDrift.Proofs.SweepInstall.Input
import IsotropicDrift.Proofs.UnitClose.Unit
import IsotropicDrift.Proofs.UpdateExistsNl.Main

/-!
# A run through stage `n` extends to stage `n + 1` (Section 6, Section 13)

`updfin_exists_run_succ`: given `p.update`(a), every run through stage `n` with `𝒮(i)`, `i ≤ n`,
has an extension through stage `n + 1` with the same states and reference scalars through stage
`n` and the same updates of the steps `< n`.  The installation of step `n` is solved with the
unit trace solutions, which use `p.update`(a).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Extension of a run by one stage**, from `p.update`(a). -/
theorem updfin_exists_run_succ (hd : 3 ≤ d)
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
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∃ run' : Run d, ExistsRunAgree n run run' ∧ IsRunUpTo p kit P X run' (n + 1) := by
  have hinst := exists_install_of_inputs hd (unit_trace_solution_of_update_a hd h_update_a)
    (installation_sweep_input hd) repair_cutoffs_sweep
  refine (ForConstructionsK.and (ForConstructionsK.and (update_exists_unique hd) hinst)
    (existsrun_stepReference hd)).mono ?_
  intro p kit Ω _ P X ⟨⟨hupd, hins⟩, hsigma⟩ run n hRun hI
  refine existsrun_extend (fun r m hr hS ω hω => ?_) hsigma
    (fun r m hr hS hstep ω hω => hins r m hr hS hstep ω hω _ rfl) run n hRun hI
  obtain ⟨upd, f, h, -⟩ := hupd r m hr hS ω hω
  exact ⟨upd, f, h⟩

end IsotropicDrift.Construction

end
