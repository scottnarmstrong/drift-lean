/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContractionStep2.StepExcess
import IsotropicDrift.Proofs.Faces.Energy
import IsotropicDrift.Proofs.CloseHarmonic.Faces
import IsotropicDrift.Proofs.GaugeSensFinal.Main
import IsotropicDrift.Proofs.GaugeSens.MarkedClosure

/-!
# `p.contraction.step`(b), closed

`contraction_step_excess_of_inputs` with the faces estimates, the gauge-sensitivity lemma and the
marked-closure properties discharged by their library proofs.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Proposition `p.contraction.step`(b) (Section 4). -/
theorem contraction_step_excess (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      InductionHypothesis p kit P X run n →
      ∀ ω, InRealizationSpace p.Lam ω → ∀ z, good p kit run (n + 1) z ω →
      ∀ y : Fin d → ℤ,
        cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)) →
        ExcessAtMost (cube (latticePoint y) (p.S.r (n + 1)))
          (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
            (cube (latticePoint y) (p.S.r (n + 1))))
          (run.sigma (n + 1)) (p.S.eps (n + 1) / 8) :=
  contraction_step_excess_of_inputs hd (faces_energy hd) (faces_gradient hd)
    (gauge_sensitivity hd) (marked_closure_props hd)

end IsotropicDrift.Construction

end
