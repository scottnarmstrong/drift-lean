/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateD.Final
public import IsotropicDrift.Proofs.UpdateDSymm.CellOdd
public import IsotropicDrift.Proofs.UpdateDSymm.SubCov
public import IsotropicDrift.Proofs.UpdateCovarianceClose.Covariance
import IsotropicDrift.Proofs.UpdateLinReg.LinBd
import IsotropicDrift.Proofs.UpdateLinReg.Main
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# `p.update`(d) from the statement `contraction_test`, `update_exists_unique` and `hborel` (Section 4)

`update_d_of_inputs2` is the statement `update_d` with the
three inputs written out as hypotheses:

* `contraction_test` (locality and covariance of
  `Contr_n`, and the tail `e.contr.tail`);
* `update_exists_unique` (well-posedness of `d.update`);
* `hborel`, the cell masses `Y_W` of the substep tests are a Borel function of `ω_{m_n}` on
  `x_W + 0.4 D_ν □₀` (Step 3 (iii), Section 11).

The oddness of the cell masses under the inversion through `x_W` (Step 3 (i)) and the covariance of
the substep tests are proved here (`cell_mass_odd`, `substep_covariant`); `e.upd.linbd` and the
regularity of the linear pair are `linbd_of_run`, `linreg_of_run`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.UpdateConcentration

variable {d : ℕ}

/-- **`p.update`(d)** (Section 4) from the statement `contraction_test`, the statement
`update_exists_unique` and `hborel`. -/
theorem update_d_of_inputs2 (hd : 3 ≤ d)
    (contraction_test : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      (∀ z, MeasurableSet[realSigmaOn p.Lam (p.S.m n)
            (cube (latticePoint z) (5 * p.S.r (n + 1)))]
          {ω : RealSpace d p.Lam | contrTest p run n (good p kit run n) z ω.1}) ∧
      IsCovariantEvents (fun z => contrTest p run n (good p kit run n) z) ∧
      ∀ z, P {ω | ¬ contrTest p run n (good p kit run n) z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (2 * p.K.delta1 p.α) / 2))))
    (update_exists_unique :
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∃ (upd : FieldPair d) (f : ℕ → PDE.Vec d → PDE.Vec d),
            UpdateRel p kit n (run.sigma n)
              ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd f ∧
            ∀ (upd' : FieldPair d) (f' : ℕ → PDE.Vec d → PDE.Vec d),
              UpdateRel p kit n (run.sigma n)
                ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd' f' →
              upd'.rho = upd.rho ∧ upd'.h = upd.h ∧
              upd'.drho =ᵐ[volume] upd.drho ∧
              (∀ i j, upd'.dh i j =ᵐ[volume] upd.dh i j) ∧
              ∀ ν ≤ nSub d, f' ν =ᵐ[volume] f ν)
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
  refine update_d_of_inputs hd ?_ hborel
    (cell_mass_odd hd update_exists_unique (linbd_of_run hd) (linreg_of_run hd))
    (substep_covariant hd update_exists_unique (linbd_of_run hd) (linreg_of_run hd))
  refine ForConstructionsK.mono contraction_test ?_
  intro p kit Ω _ P X h run n hrun hIH hsref z
  exact (h run n hrun hIH hsref).2.2 z

end IsotropicDrift.UpdateD

end
