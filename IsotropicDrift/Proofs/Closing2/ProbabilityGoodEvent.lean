/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.LocalComp
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Frozen.Defs.ShiftField
import IsotropicDrift.Proofs.Closing.ProbabilityGoodEvent

/-!
# The statement `probability_good_event` from the open core

`probability_good_event_of_core`: the statement `probability_good_event`
(Proposition `p.probability`, Section 4) from
the statement `update_d`, each written out as in its statement.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The statement `probability_good_event` from the statement `update_d`. -/
theorem probability_good_event_of_core (hd : 3 ≤ d)
    -- `update_d`
    (h_update_d :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalEvents p.Lam (p.S.m n) (29 * p.S.r (n + 1)) (stageTest p kit run n) ∧
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (stageTest p kit run n)) ∧
      ∀ z : Fin d → ℤ, P {ω | ¬ stageTest p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α))))) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ z, P {ω | ¬ good p kit run (n + 1) z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2))) :=
  probability_good_event_of_open hd h_update_d

end IsotropicDrift.Construction

end
