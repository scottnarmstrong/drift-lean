/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Frozen.Defs.ShiftField
public import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Proofs.UpdateAMeas.Run
import IsotropicDrift.Proofs.UpdateAClose.Main
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# `p.update`(a) (Section 4, Section 11)

* `update_meas_of_run`: the local integrals of the output of the update of a run are measurable
  for `F_{m_{n+1}}(ℝ^d)` (Section 11), the hypothesis `hmeas` of `update_a_of_measurable`;
* `update_a`: the whole of Proposition `p.update`(a);
* `uam_subResid_measVecField_of_run`: every substep residual `run.subResid n · ν` of a run is a
  measurable random vector field for `F_{m_n}(ℝ^d)`;
* `uam_mask_measurableSet_of_run`: the points of the mask `𝒫_n^-` of a run are
  `F_{m_n}(ℝ^d)`-measurable.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set IsotropicDrift.Foundations.MeasFields
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **The output of the update of a run is measurable** (Section 11): for every run through stage
`n` satisfying the induction hypothesis and the update relation of step `n`, the local integrals of
the updated pair are `F_{m_{n+1}}(ℝ^d)`-measurable on the realization space. -/
theorem update_meas_of_run (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          (fun ω : RealSpace d p.Lam => localIntegrals U (run.upd n ω.1).values) :=
  ForConstructionsK.mono (Proofs.UpdateAMeas.uam_run_measurable hd)
    fun _ _ _ _ _ _ h run n hRun hInd hupd => (h run n hRun hInd hupd).2.1

/-- **The substep residuals of a run are measurable random vector fields** for `F_{m_n}(ℝ^d)`
(Section 11), for `ν ≤ n_sub`. -/
theorem uam_subResid_measVecField_of_run (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν ≤ nSub d,
        @MeasVecField (RealSpace d p.Lam) (realSigmaOn p.Lam (p.S.m n) univ) d (Fin d)
          (fun ω x => run.subResid n ω.1 ν x) :=
  ForConstructionsK.mono (Proofs.UpdateAMeas.uam_run_measurable hd)
    fun _ _ _ _ _ _ h run n hRun hInd hupd => (h run n hRun hInd hupd).2.2.1

/-- **The points of the mask `𝒫_n^-` of a run are measurable** for `F_{m_n}(ℝ^d)` (Section 13),
for a run through stage `n`. -/
theorem uam_mask_measurableSet_of_run (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ x : PDE.Vec d, @MeasurableSet (RealSpace d p.Lam) (realSigmaOn p.Lam (p.S.m n) univ)
        {ω | x ∈ (RepairCtx.ofRun p (good p kit run) run ω.1).mask n} :=
  ForConstructionsK.mono (Proofs.UpdateAMeas.uam_run_measurable hd)
    fun _ _ _ _ _ _ h run n hRun hInd hupd => (h run n hRun hInd hupd).2.2.2

/-- **Proposition `p.update`(a)** (Section 4): the updated pair lies in `W^{1,2d}_loc`, its matrix
field is skew, and the pair is a local rule of reach `9T` at level `m_{n+1}`,
`χ = ρ'_{n+1}/ρ_n > 0`, `‖χ - 1‖_∞ + ‖1_{V_ext} 𝕛'‖_∞ ≤ Λ_n M_g` with `𝕛' = h'_{n+1} - χ h_n`;
off `𝒲₄`: `|ρ' - ρ_n| + |h' - h_n| ≤ c_eff 2^{-(n+4)}` and `|a'_{n+1} - Id| ≤ 2 c_eff`.
`Λ_n = C_d^{n+1}`. -/
theorem update_a (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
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
  refine ForConstructionsK.mono (ForConstructionsK.and (update_a_of_measurable hd)
    (update_meas_of_run hd)) ?_
  intro p kit Ω _ P X ⟨h, hmeas⟩ run n hRun hInd hupd
  exact h run n hRun hInd hupd (hmeas run n hRun hInd hupd)

end IsotropicDrift.Construction

end
