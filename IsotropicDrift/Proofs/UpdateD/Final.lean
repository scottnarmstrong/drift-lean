/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateD.Main
public import IsotropicDrift.Proofs.UpdateD.Local
public import IsotropicDrift.Proofs.UpdateD.Covariance
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# `p.update`(d) from its inputs (Section 4, Section 11)

`update_d_of_inputs` is the statement `update_d`
 with these inputs, which are proved elsewhere in the library, written out
as hypotheses:

* `hcontr`: the tail of the contraction test (the third clause of the statement `contraction_test`; its
  first two clauses, locality and covariance, are `contrTest_measurable_covariant`);
* `hborel`, `hodd`: the cell masses `Y_W` of the substep tests are a Borel function of `ω_{m_n}`
  on `x_W + 0.4 D_ν □₀` (Step 3 (iii), Section 11) and change sign under the inversion
  `y ↦ 2 x_W - y` (Step 3 (i), the covariance of `u_{W,k}`, `q̂` and `f_ν`, Section 11);
* `hsubcov`: the covariance of the substep tests.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.UpdateConcentration

variable {d : ℕ}

theorem update_d_of_inputs (hd : 3 ≤ d)
    (hcontr : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      ∀ z : Fin d → ℤ, P {ω | ¬ contrTest p run n (good p kit run n) z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (2 * p.K.delta1 p.α) / 2))))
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
          (cube (cellCenter p n z k) (0.4 * updateRange p C₁ n ν))] Yh)
    (hodd : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν < nSub d, ∀ (z k : Fin d → ℤ) (ω : RealSpace d p.Lam) (Y₁ Y₂ : PDE.Vec d),
        IsCellMass p kit n ν
          ((RepairCtx.ofRun p (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False)
            run ω.1).mask n) (run.state n ω.1) ω.1 (run.subResid n ω.1 ν)
          (cellCenter p n z k) Y₁ →
        IsCellMass p kit n ν
          ((RepairCtx.ofRun p (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False)
            run (reflectR (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) ω.1)).mask n)
          (run.state n (reflectR (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) ω.1))
          (reflectR (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) ω.1)
          (run.subResid n (reflectR (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) ω.1) ν)
          (cellCenter p n z k) Y₂ → Y₂ = -Y₁)
    (hsubcov : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧
        ∀ ν < nSub d, substepAt p kit run n ν (fun j (_ : j ≤ n) => good p kit run j) z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (fun z ω => ∀ ν < nSub d,
          substepAt p kit run n ν (fun j (_ : j ≤ n) => good p kit run j) z ω))) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalEvents p.Lam (p.S.m n) (29 * p.S.r (n + 1)) (stageTest p kit run n) ∧
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (stageTest p kit run n)) ∧
      ∀ z : Fin d → ℤ, P {ω | ¬ stageTest p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α)))) := by
  refine (((update_d_local_of_inputs hd hborel).and (update_d_cov_of_inputs hd hsubcov)).and
    (update_d_tail_of_inputs hd hcontr hborel hodd)).mono ?_
  intro p kit Ω _ P X ⟨⟨hl, hc⟩, ht⟩ run n hrun hind hsref hupd
  obtain ⟨hc2, hc3⟩ := hc run n hrun hind hsref hupd
  exact ⟨hl run n hrun hind hsref hupd, hc2, hc3, ht run n hrun hind hsref hupd⟩

end IsotropicDrift.UpdateD

end
