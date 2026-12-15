/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCClose.Main
import IsotropicDrift.Proofs.UpdateOverlapFacts.Overlap
import IsotropicDrift.Proofs.UpdateOverlapFacts.Compare

/-!
# `update_c`

**Proposition `p.update`(c)** (Section 4), with no hypotheses: `update_c_of_substep` (the induction
on the substeps) applied to `updc_h6_of_cellfacts` (the new residual estimate `newres_outgoing`
with `(H-ov)` and `(H-cmp)` from the cell facts).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Proposition `p.update`(c)** (Section 4): on `𝒢_{n+1}(z)` every selected hole meeting
`z + 34T□₀` passes and every cube `W ⊆ z + 34T□₀` of side `T` satisfies
`T ‖1_{ℝ^d∖𝒫_n^-} e'_{n+1}‖_{L̲^{2d}(W)} ≤ ½ ε_{n+1} L_{n+1}^{-5/4}`. -/
theorem update_c (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        good p kit run (n + 1) z ω →
        (∀ D : Hole d, IsSelectedHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D →
          (D.carrier ∩ cube (latticePoint z) (34 * p.S.r (n + 1))).Nonempty →
          IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D) ∧
        ∀ x : PDE.Vec d, cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1)) →
          ENNReal.ofReal (p.S.r (n + 1)) *
              avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1)))
                (((RepairCtx.ofRun p (good p kit run) run ω).mask n)ᶜ.indicator fun y => PDE.vecEuclideanNorm
                  (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
                    (run.upd n ω).dh y)) ≤
            ENNReal.ofReal (1 / 2 * p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ))) :=
  update_c_of_substep hd (updc_h6_of_cellfacts hd (UpdateOverlapFacts.overlap_of_run_final hd)
    (UpdateOverlapFacts.compare_current_of_run_final hd))

end IsotropicDrift.Construction

end
