/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.StageZero.StageZero

/-!
# Theorem `t.induction` from the induction step (Section 5)

Strong induction on `n`: `stage_zero` (in this library) gives `𝒮(0)`, and the induction step
(`induction_succ`, repeated verbatim as the input) gives
`𝒮(n+1)` from `𝒮(0), …, 𝒮(n)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `t.induction` from the induction step (Section 5). The input is the statement
`induction_succ`. -/
theorem induction_of_succ (hd : 3 ≤ d)
    (h_induction_succ : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      InductionHypothesis p kit P X run (n + 1))

    : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      IsRun p kit P X run →
      ∀ n, InductionHypothesis p kit P X run n := by
  refine ((stage_zero hd).and h_induction_succ).mono ?_
  intro p kit Ω _ P X h run hrun n
  obtain ⟨h0, hs⟩ := h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact h0 run (hrun.upTo 0)
    | succ n => exact hs run n (hrun.upTo (n + 1)) (fun i hi => ih i (by omega))

end IsotropicDrift.Construction

end
