/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
import IsotropicDrift.Proofs.Closing3.ContractionTest
import IsotropicDrift.Proofs.UpdateDSymm.Final
import IsotropicDrift.Proofs.UpdateExistsNl.Main

/-!
# `p.update`(d) from `hborel` alone (Section 4)

`update_d_of_hborel` is the statement `update_d` with the single
hypothesis `hborel`: the cell masses `Y_W` of the substep tests are a Borel function of `ω_{m_n}`
on `x_W + 0.4 D_ν □₀` (Step 3 (iii), Section 11). The inputs `contraction_test` and
`update_exists_unique` of `update_d_of_inputs2` are proved.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateConcentration

variable {d : ℕ}

/-- **`p.update`(d)** (Section 4) from the Borel measurability `hborel` of the cell masses. -/
theorem update_d_of_hborel (hd : 3 ≤ d)
    (hborel : ForConstructionsKC fun C₁ p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν < nSub d, ∀ (z k : Fin d → ℤ), ∃ Yh : RealSpace d p.Lam → PDE.Vec d,
        (∀ ω : RealSpace d p.Lam, IsCellMass p kit n ν
          ((RepairCtx.ofRun p (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False)
            run ω.1).mask n) (run.state n ω.1) ω.1 (run.subResid n ω.1 ν)
          (cellCenter p n z k) (Yh ω)) ∧
        Measurable[realSigmaOn p.Lam (p.S.m n)
          (cube (cellCenter p n z k) (0.4 * updateRange p C₁ n ν))] Yh) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalEvents p.Lam (p.S.m n) (29 * p.S.r (n + 1)) (stageTest p kit run n) ∧
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (stageTest p kit run n)) ∧
      ∀ z : Fin d → ℤ, P {ω | ¬ stageTest p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α)))) :=
  IsotropicDrift.UpdateD.update_d_of_inputs2 hd (contraction_test hd) (update_exists_unique hd)
    hborel

end IsotropicDrift.Construction

end
