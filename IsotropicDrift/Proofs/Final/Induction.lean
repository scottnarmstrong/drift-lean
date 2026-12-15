/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Final.Update
import IsotropicDrift.Proofs.Final.Records
import IsotropicDrift.Proofs.Final.Install
import IsotropicDrift.Proofs.Final.Probability
import IsotropicDrift.Proofs.Closing3.ExistsRun
import IsotropicDrift.Proofs.Closing2.RunUnique
import IsotropicDrift.Proofs.Closing2.InductionSucc
import IsotropicDrift.Proofs.Closing3.Induction
import IsotropicDrift.Proofs.UpdateAMeas.Main

/-!
# The statements `exists_run`, `run_unique`, `induction_succ`, `induction` (Section 3, Section 5)

The statements on this part of the construction, from `update_a`, `update_d` and the
library statements of `Final`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `exists_run`: the construction is well defined (`d.state`(ii), Section 6). -/
theorem exists_run (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X =>
      ∃ run : Run d, IsRun p kit P X run :=
  exists_run_of_core2 hd
    (h_update_a := update_a hd)
    (h_update_d := update_d hd)
    (h_records_and_sealing := records_and_sealing hd)
    (h_records_measurable := records_measurable hd)
    (h_moments := moments hd)

/-- `run_unique`: two runs agree on the realization space (Section 6).
Both runs supply continuous `IsRepresentative` fields. Values therefore agree pointwise
and the locally `L^{2d}` weak gradients agree a.e. -/
theorem run_unique (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run run' : Run d,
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
        (∀ i j, (run.upd n ω).dh i j =ᵐ[volume] (run'.upd n ω).dh i j) :=
  run_unique_of_core hd
    (h_update_a := update_a hd)
    (h_update_d := update_d hd)
    (h_records_and_sealing := records_and_sealing hd)
    (h_records_measurable := records_measurable hd)
    (h_installed_fields := installed_fields hd)
    (h_moments := moments hd)

/-- The induction step assembled in Section 5: `𝒮(0), …, 𝒮(n)` give `𝒮(n+1)`. -/
theorem induction_succ (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      InductionHypothesis p kit P X run (n + 1) :=
  induction_succ_of_core hd
    (h_update_a := update_a hd)
    (h_update_d := update_d hd)
    (h_records_and_sealing := records_and_sealing hd)
    (h_records_measurable := records_measurable hd)
    (h_installed_fields := installed_fields hd)
    (h_moments := moments hd)

/-- Theorem `t.induction` (Section 3). -/
theorem induction (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      IsRun p kit P X run →
      ∀ n, InductionHypothesis p kit P X run n :=
  induction_of_core2 hd
    (h_update_a := update_a hd)
    (h_update_d := update_d hd)
    (h_records_and_sealing := records_and_sealing hd)
    (h_records_measurable := records_measurable hd)
    (h_moments := moments hd)

end IsotropicDrift.Construction
