/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMeasMass.Final
public import IsotropicDrift.Proofs.UpdateMeasMass.Substeps
public import IsotropicDrift.Proofs.UpdateD.Local
import IsotropicDrift.Proofs.ContrLocality.Main
import IsotropicDrift.Proofs.ContractionStep.FailureLocal
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# The tests of the stage are `F_{m_n}(ℝ^d)`-measurable events (Section 11, Section 6)

The contraction test, the substep tests and the stage test of step `n` are, for each `z`, events of the
σ-algebra `F_{m_n}(ℝ^d)` of the realization space: they are local (Borel on `z + 58 T □₀`), and
local events are measurable for the whole space.  The inputs are the measurability of the residuals
`f_ν` and of the points of the mask (`update_d_borel_of_inputs`).
-/

public section

open MeasureTheory Filter Set

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.UpdateConcentration

variable {d : ℕ}

/-- **The tests of step `n` are measurable events** (Section 11). -/
theorem update_d_tests_measurable (hd : 3 ≤ d)
    (hfres : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν < nSub d, @Foundations.MeasFields.MeasVecField (RealSpace d p.Lam)
        (realSigmaOn p.Lam (p.S.m n) univ) d (Fin d) (fun ω x => run.subResid n ω.1 ν x))
    (hmask : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ x : PDE.Vec d, @MeasurableSet (RealSpace d p.Lam) (realSigmaOn p.Lam (p.S.m n) univ)
        {ω | x ∈ (RepairCtx.ofRun p (good p kit run) run ω.1).mask n}) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ z : Fin d → ℤ,
        MeasurableSet[realSigmaOn p.Lam (p.S.m n) univ]
          {ω : RealSpace d p.Lam | contrTest p run n (good p kit run n) z ω.1} ∧
        (∀ ν < nSub d, MeasurableSet[realSigmaOn p.Lam (p.S.m n) univ]
          {ω : RealSpace d p.Lam |
            substepAt p kit run n ν (fun j (_ : j ≤ n) => good p kit run j) z ω.1}) ∧
        MeasurableSet[realSigmaOn p.Lam (p.S.m n) univ]
          {ω : RealSpace d p.Lam | stageTest p kit run n z ω.1} := by
  have hborel := update_d_borel_of_inputs hd hfres hmask
  refine ((contrTest_measurable_covariant hd).and
    ((update_d_substeps_local_of_inputs hd hborel).and
      (update_d_local_of_inputs hd hborel))).mono ?_
  intro p kit Ω _ P X ⟨hc, hs, hst⟩ run n hrun hind hsref hupd z
  refine ⟨?_, fun ν hν => ?_, ?_⟩
  · exact realSigmaOn_mono_region (subset_univ _) _ ((hc run n hrun (hind n le_rfl) hsref).1 z)
  · exact realSigmaOn_mono_region (subset_univ _) _ (hs run n hrun hind hsref hupd ν hν z)
  · exact realSigmaOn_mono_region (subset_univ _) _ (hst run n hrun hind hsref hupd z)

end IsotropicDrift.UpdateD

end
