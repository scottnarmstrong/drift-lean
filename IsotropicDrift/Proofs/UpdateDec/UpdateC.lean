/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDec.Main
public import IsotropicDrift.Proofs.UpdateStep7.Main
public import IsotropicDrift.Proofs.UpdateLinReg.UpdateB

/-!
# `update_c` from the substep statement (H6) alone

`update_c_of_substep`: the statement `update_c` (Section 4) from the one-substep statement `h6` of Step 6.
The hypotheses `hb` and `hdec` of `update_c_of_update_b_and_substep` are discharged: `hb` is the library
`update_b`, and `hdec` is `update_hdec` (the decomposition of `e'_{n+1}` on `E'` and the exterior
bound, with the constants `2`, `Λ_n M/2`, `8` of the statement and `C = 9`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`update_c`** (Section 4) from the statement (H6) of one substep. -/
theorem update_c_of_substep (hd : 3 ≤ d)
    (h6 : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        good p kit run (n + 1) z ω → ∀ ν < nSub d,
        (∀ y : PDE.Vec d, cube y (substepScale p n ν) ⊆
            cube (latticePoint z) (step7IncomingSide p n ν) →
          ENNReal.ofReal (substepScale p n ν) *
              vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (run.subResid n ω ν) ≤
            ENNReal.ofReal (substepD p n ν)) →
        ∀ y : PDE.Vec d, cube y (substepScale p n (ν + 1)) ⊆
            cube (latticePoint z) (workSide p n ν) →
          ENNReal.ofReal (substepScale p n (ν + 1)) *
              vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n (ν + 1)))
                (run.subResid n ω (ν + 1)) ≤
            ENNReal.ofReal (substepD p n (ν + 1))) :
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
  update_c_of_update_b_and_substep hd h6 (update_b hd) (update_hdec hd)

end IsotropicDrift.Construction

end
