/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Frozen.Defs.ShiftField
public import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Proofs.UpdateDClose.Level
import IsotropicDrift.Proofs.UpdateDClose.Mask
import IsotropicDrift.Proofs.Closing3.UpdateD
import IsotropicDrift.Proofs.UpdateMeasMass.Final
import IsotropicDrift.Proofs.UpdateMeasMass.RunLocal
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# `p.update`(d) from `p.update`(a) and the measurability of the substep residuals (Section 4)

* `updfin_subResid_measVecField_of_succ`: a substep residual `f_ν` which is a measurable random
  vector field for `F_{m_{n+1}}(ℝ^d)` is one for `F_{m_n}(ℝ^d)`, since it only reads
  `(a, b₀, …, b_{m_n})` (Section 11);
* `update_d_of_update_a_and_hfres`: the statement `update_d` from the statement `update_a` and the
  measurability of the residuals `f_ν`, `ν < n_sub`;
* `update_d_of_update_a_and_umease`: the same with the residuals in the form `ν ≤ n_sub`, without
  the reference scalar;
* `update_d_of_umease_facts`: the statement `update_d` from the measurability of the residuals and of
  the points of the mask.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.MeasFields

variable {d : ℕ}

/-- **The substep residuals descend to the level `m_n`** (Section 11): `f_ν` only reads
`(a, b₀, …, b_{m_n})`. -/
theorem updfin_subResid_measVecField_of_succ (hd : 3 ≤ d)
    (hres : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν ≤ nSub d,
        @MeasVecField (RealSpace d p.Lam) (realSigmaOn p.Lam (p.S.m (n + 1)) univ) d (Fin d)
          (fun ω x => run.subResid n ω.1 ν x)) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν ≤ nSub d,
        @MeasVecField (RealSpace d p.Lam) (realSigmaOn p.Lam (p.S.m n) univ) d (Fin d)
          (fun ω x => run.subResid n ω.1 ν x) := by
  refine (ForConstructionsK.and hres (update_subResid_determined_upTo hd)).mono ?_
  intro p kit Ω _ P X ⟨hsucc, hdet⟩ run n hRun hI hstep ν hν
  refine measVecField_realSigmaOn_univ_of_level (hsucc run n hRun hI hstep ν hν)
    fun ω ω' ha hb => ?_
  have hcover : (⋃ k : ℕ, Metric.ball (0 : PDE.Vec d) ((k : ℝ) + 1)) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [mem_ball_zero_iff]
    linarith only [hk]
  rw [← Measure.restrict_univ (μ := (volume : Measure (PDE.Vec d))), ← hcover]
  refine (ae_restrict_iUnion_iff _ _).2 fun k => ?_
  exact hdet run n hRun hI hstep _ Metric.isOpen_ball Metric.isBounded_ball ν hν ω ω'
    ⟨by rw [ha], fun j hj => by rw [hb j hj]⟩

/-- **`p.update`(d)** (Section 4) from `p.update`(a) and the measurability of the residuals
`f_ν`, `ν < n_sub`. -/
theorem update_d_of_update_a_and_hfres (hd : 3 ≤ d)
    -- `update_a`
    (h_update_a :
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
          OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)))
    -- the residuals are measurable
    (hfres : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν < nSub d, @Foundations.MeasFields.MeasVecField (RealSpace d p.Lam)
        (realSigmaOn p.Lam (p.S.m n) univ) d (Fin d) (fun ω x => run.subResid n ω.1 ν x)) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalEvents p.Lam (p.S.m n) (29 * p.S.r (n + 1)) (stageTest p kit run n) ∧
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (stageTest p kit run n)) ∧
      ∀ z : Fin d → ℤ, P {ω | ¬ stageTest p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α)))) := by
  refine update_d_of_hborel hd (UpdateD.update_d_borel_of_inputs hd hfres ?_)
  refine (updfin_mask_measurableSet hd h_update_a).mono ?_
  intro p kit Ω _ P X h run n hRun hI _ _ x
  exact h run n hRun hI x

/-- **`p.update`(d)** (Section 4) from `p.update`(a) and the measurability of the residuals
`f_ν`, `ν ≤ n_sub`. -/
theorem update_d_of_update_a_and_umease (hd : 3 ≤ d)
    -- `update_a`
    (h_update_a :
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
          OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)))
    -- the residuals are measurable
    (hres : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν ≤ nSub d,
        @MeasVecField (RealSpace d p.Lam) (realSigmaOn p.Lam (p.S.m n) univ) d (Fin d)
          (fun ω x => run.subResid n ω.1 ν x)) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalEvents p.Lam (p.S.m n) (29 * p.S.r (n + 1)) (stageTest p kit run n) ∧
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (stageTest p kit run n)) ∧
      ∀ z : Fin d → ℤ, P {ω | ¬ stageTest p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α)))) := by
  refine update_d_of_update_a_and_hfres hd h_update_a (hres.mono ?_)
  intro p kit Ω _ P X h run n hRun hI _ hstep ν hν
  exact h run n hRun hI hstep ν hν.le

/-- **`p.update`(d)** (Section 4) from the measurability of the residuals `f_ν`, `ν ≤ n_sub`,
and of the points of the mask `𝒫_n^-`. -/
theorem update_d_of_umease_facts (hd : 3 ≤ d)
    (hres : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν ≤ nSub d,
        @MeasVecField (RealSpace d p.Lam) (realSigmaOn p.Lam (p.S.m n) univ) d (Fin d)
          (fun ω x => run.subResid n ω.1 ν x))
    (hmask : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ x : PDE.Vec d, @MeasurableSet (RealSpace d p.Lam) (realSigmaOn p.Lam (p.S.m n) univ)
        {ω | x ∈ (RepairCtx.ofRun p (good p kit run) run ω.1).mask n}) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalEvents p.Lam (p.S.m n) (29 * p.S.r (n + 1)) (stageTest p kit run n) ∧
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (stageTest p kit run n)) ∧
      ∀ z : Fin d → ℤ, P {ω | ¬ stageTest p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α)))) := by
  refine update_d_of_hborel hd (UpdateD.update_d_borel_of_inputs hd (hres.mono ?_)
    (hmask.mono ?_))
  · intro p kit Ω _ P X h run n hRun hI _ hstep ν hν
    exact h run n hRun hI hstep ν hν.le
  · intro p kit Ω _ P X h run n hRun hI _ hstep x
    exact h run n hRun hI hstep x

end IsotropicDrift.Construction

end
