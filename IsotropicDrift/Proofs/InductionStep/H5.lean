/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# (H5) of the induction step (Section 5, `p.probability`)

`𝒮(n+1)` (H5) is Proposition `p.probability` (Section 4). The input is the statement
`probability_good_event`, repeated verbatim.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (H5) at stage `n + 1` (Section 5): the input is the statement
`probability_good_event`. -/
theorem h5_succ_of_inputs
    (h_probability_good_event : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ z, P {ω | ¬ good p kit run (n + 1) z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2))))
    : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ z, P {ω | ¬ good p kit run (n + 1) z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2))) :=
  h_probability_good_event

end IsotropicDrift.Construction

end
