/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateAClose.Covariance
public import IsotropicDrift.Proofs.UpdateAClose.Determined
public import IsotropicDrift.Proofs.UpdateLinReg.Bounds
import IsotropicDrift.Proofs.UpdateSubstepLocal.Passing
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.UpdateLinReg.LinBd
import IsotropicDrift.Proofs.UpdateLinReg.Main

/-!
# The statement `update_a` from the global measurability of the output (Section 4, Section 11)

`update_a_local_of_measurable`: clause one of `update_a` (locality with reach `9 r_{n+1}`) from the
global measurability of the local integrals of the output; `update_a_of_measurable`: the whole
conclusion of the statement `update_a` (first clause, covariance, bounds), the measurability being the
only input. `h_linbd`, `h_linreg`, the passing-hole premises and `update_exists_unique` are proved.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **(Loc) of the update with reach `9 r_{n+1}`** (Section 11), first clause of `p.update`(a),
for a run up to `n` and the update relation of step `n`, from the global measurability of the
local integrals of the output. -/
theorem update_a_local_of_measurable (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      (∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          (fun ω : RealSpace d p.Lam => localIntegrals U (run.upd n ω.1).values)) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) := by
  refine ForConstructionsK.mono (ForConstructionsK.and
    (subLoc_passing_premises hd (linbd_of_run hd) (linreg_of_run hd))
    (aclose_isLocalFieldPair_of_measurable hd)) ?_
  intro p kit Ω _ P X ⟨hpass, h⟩ run n hRun hInd hupd hmeas
  exact h run n hRun hInd hupd (hpass run n hRun (hInd n le_rfl)) hmeas

/-- **`update_a` from the global measurability** (Section 4): the conclusion of the statement `update_a`,
verbatim, for a run up to `n` with the induction prefix and `updateStepRel` on the
realization space, with one further hypothesis: the global measurability of the local integrals of
the output of the update (the form `hmeas` of `update_isLocalFieldPair_of_linreg`). -/
theorem update_a_of_measurable (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      (∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          (fun ω : RealSpace d p.Lam => localIntegrals U (run.upd n ω.1).values)) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) ∧
      (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
        (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
      (∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
          (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h) ∧
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        let χ : PDE.Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x
        let jj' : PDE.Vec d → PDE.Mat d := fun x =>
          (run.upd n ω).h x - χ x • (run.state n ω).fields.h x
        IsW1pLocWithGrad (2 * d : ℕ) (run.upd n ω).rho (run.upd n ω).drho ∧
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.upd n ω).h x i j)
          ((run.upd n ω).dh i j)) ∧
        (∀ x, IsSkew ((run.upd n ω).h x)) ∧
        (∀ x, 0 < χ x) ∧
        (∃ A B : ℝ, (∀ x, |χ x - 1| ≤ A) ∧
          (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels → OpNormLe (jj' x) B) ∧
          A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n) ∧
        (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
          |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
          OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
            (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
              |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
        (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
          OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)) := by
  refine ForConstructionsK.mono (ForConstructionsK.and (ForConstructionsK.and
    (update_a_local_of_measurable hd) (update_a_covariance hd)) (update_a_bounds hd)) ?_
  intro p kit Ω _ P X ⟨⟨hloc, hcov⟩, hbd⟩ run n hRun hInd hupd hmeas
  obtain ⟨hshift, hperm⟩ := hcov run n hRun hInd hupd
  exact ⟨hloc run n hRun hInd hupd hmeas, hshift, hperm, hbd run n hRun hInd hupd⟩

end IsotropicDrift.Construction

end
