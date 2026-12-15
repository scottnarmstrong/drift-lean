/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# Proposition `p.probability`, from `p.update`(d)

`probability_good_event_of_open`: the statement `probability_good_event` from statements which are proved elsewhere in the library.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `probability_good_event` (statement text) from the statements `update_d`. -/
theorem probability_good_event_of_open (hd : 3 ≤ d)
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
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α)))))
    :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ z, P {ω | ¬ good p kit run (n + 1) z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2))) :=
  probability_good_event_of_inputs hd
    (h_update_d.mono fun p kit Ω _ P X h run n hrun hIH href hrel => by
      obtain ⟨h1, h2, _, h4⟩ := h run n hrun hIH href hrel
      exact ⟨h1, h2, h4⟩)

end IsotropicDrift.Construction

end
