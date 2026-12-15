/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.ContrMean.Targets
import IsotropicDrift.Proofs.ContrPremisesA.ClaimForStep
import IsotropicDrift.Proofs.GaugeSensFinal.Main

/-!
# The contraction test (Section 10)

`contraction_test` is locality, covariance
and the tail `e.contr.tail`, with no hypothesis but `3 ≤ d`. It composes
`contraction_test_of_step` with the one-level contraction `contr_hStep` and the gauge-sensitivity
lemma `gauge_sensitivity` (`l.S`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The contraction test: locality (window `z + 5T□₀`, which implies the stated `50T`),
covariance and tail `e.contr.tail` (Section 10). -/
theorem contraction_test (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      (∀ z, MeasurableSet[realSigmaOn p.Lam (p.S.m n)
            (cube (latticePoint z) (5 * p.S.r (n + 1)))]
          {ω : RealSpace d p.Lam | contrTest p run n (good p kit run n) z ω.1}) ∧
      IsCovariantEvents (fun z => contrTest p run n (good p kit run n) z) ∧
      ∀ z, P {ω | ¬ contrTest p run n (good p kit run n) z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (2 * p.K.delta1 p.α) / 2))) :=
  contraction_test_of_step hd (gauge_sensitivity hd) (contr_hStep hd (gauge_sensitivity hd))

end IsotropicDrift.Construction

end
