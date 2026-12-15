/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContractionStep2.StepSigma
import IsotropicDrift.Proofs.Faces.Energy
import IsotropicDrift.Proofs.CloseHarmonic.Faces
import IsotropicDrift.Proofs.GaugeSensFinal.Main
import IsotropicDrift.Proofs.GaugeSens.MarkedClosure

/-!
# `p.contraction.step`(a), closed

`contraction_step_sigma_of_inputs` with the faces estimates, the gauge-sensitivity lemma and the
marked-closure properties discharged by their library proofs.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Proposition `p.contraction.step`(a) (Section 4). -/
theorem contraction_step_sigma (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      |Real.log (run.sigma (n + 1) / run.sigma n)| ≤ 4 * p.S.eps n ∧
        ((∀ i ≤ n, InductionHypothesis p kit P X run i) →
          |run.sigma (n + 1) - 1| ≤ 2 * p.K.cEff) :=
  contraction_step_sigma_of_inputs hd (faces_energy hd) (faces_gradient hd)
    (gauge_sensitivity hd) (marked_closure_props hd)

end IsotropicDrift.Construction

end
