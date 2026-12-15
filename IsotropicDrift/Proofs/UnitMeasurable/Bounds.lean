/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LocalRules
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.UnitA.Coefficient
import IsotropicDrift.Proofs.UnitA.Cutoff
import IsotropicDrift.Proofs.UnitB.GeomFacts
import IsotropicDrift.Proofs.UnitB.Prefix
import IsotropicDrift.Proofs.UpdateBoundsA.Setup
import IsotropicDrift.Proofs.UnitMeasurable.Affine
import IsotropicDrift.Foundations.MeasFields.DirichletDomains

/-!
# The data of the unit-trace problem of an admitted group (Section 13)

For a group `γ` admitted at step `n ≥ 8` of a run and a realization `ω`, from `p.update`(a) and
the induction hypothesis: `γ.radius > 0`, the gauged coefficient `a'_t` is measurable, bounded and
coercive on `W_γ`, and the drift `θ_γ e'_t` is in `L^{2d}(W_γ)`.  (These are the facts which
`unit_solution_basic_of_inputs` feeds to the solution theory, unpacked.)
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Data of the unit-trace problem of every admitted group**, from `p.update`(a). -/
theorem unit_data_of_update_a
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
            OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff))) :
    ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
          0 < γ.radius ∧ ∃ κ M : ℝ, 0 < κ ∧
          AEStronglyMeasurable ((RepairCtx.ofRun p (good p kit run) run ω).aNew n)
            (volume.restrict (repairBall γ)) ∧
          (∀ᵐ x ∂volume.restrict (repairBall γ), ∀ ξ : PDE.Vec d,
            PDE.vecEuclideanNorm (PDE.matVecMul ((RepairCtx.ofRun p (good p kit run) run ω).aNew n x)
              ξ) ≤ M * PDE.vecEuclideanNorm ξ) ∧
          (∀ᵐ x ∂volume.restrict (repairBall γ), ∀ ξ : PDE.Vec d,
            κ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul
              ((RepairCtx.ofRun p (good p kit run) run ω).aNew n x) ξ)) ∧
          ∀ k : Fin d, MemLp (fun x => ((RepairCtx.ofRun p (good p kit run) run ω).theta n γ x •
            (RepairCtx.ofRun p (good p kit run) run ω).eNew n x) k) (2 * d : ℕ)
            (volume.restrict (repairBall γ)) := by
  have hP := forParameters_and (unit_group_cutoff (d := d)) (forParameters_lam_le_c0 (d := d))
  have hK := h_update_a.and (forConstructionsK_of_forParameters hP)
  refine hK.mono ?_
  rintro p kit Ω _ P X ⟨hua, hcut, hL1, hL2⟩ run n hn hrun hI hupd ω hω γ hγ
  have hIn := hI n le_rfl
  have hst : IsAdmissibleHierarchy p.S n (run.state n ω).labels ∧
      LabelCountFive p.S (run.state n ω).labels := hIn.h2 ω hω
  obtain ⟨hR, hθc, hθ1, hθ0⟩ := hcut (RepairCtx.ofRun p (good p kit run) run ω) rfl n hn
    hst.1 hst.2 γ hγ
  obtain ⟨-, -, hskew, hχ, -⟩ := (hua run n hrun hI hupd).2.2.2 ω hω
  have hρ (x : PDE.Vec d) : 0 < (run.upd n ω).rho x := by
    have hρn : 0 < (run.state n ω).fields.rho x := (hIn.h3 ω hω).2.2.1 x
    have h := mul_pos (hχ x) hρn
    rwa [div_mul_cancel₀ _ hρn.ne'] at h
  have hclose := a_close_ae hω hL1 hL2
  have hcoer : ∀ᵐ y ∂(volume : Measure (PDE.Vec d)), ∀ ξ : PDE.Vec d,
      PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (ω.a y) ξ) :=
    hω.2.1.mono fun _ hy ξ => (hy ξ).1
  have hrep := (hupd ω hω).1
  have hδ : 0 ≤ p.K.cEff / 8 := by
    have := p.K.cEff_pos
    positivity
  have hδ1 : p.K.cEff / 8 ≤ 1 := by
    have := p.K.cEff_le
    linarith only [this]
  have hWb : Bornology.IsBounded (repairBall γ) := Foundations.MeasFields.isBounded_eBall _ _
  have hWm : MeasurableSet (repairBall γ) := (IsotropicDrift.Proofs.UnitMeasurable.unitMeas_isOpen_eBall _ _).measurableSet
  have ham : AEStronglyMeasurable ((RepairCtx.ofRun p (good p kit run) run ω).aNew n)
      (volume.restrict (repairBall γ)) :=
    unit_coeff_aestronglyMeasurable hω.1 hrep
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (repairBall γ), ∀ v : PDE.Vec d,
      PDE.vecEuclideanNorm (PDE.matVecMul ((RepairCtx.ofRun p (good p kit run) run ω).aNew n x) v) ≤
        M * PDE.vecEuclideanNorm v :=
    unit_coeff_bound hrep hδ hclose hWb hWm
  obtain ⟨κ, hκ, hell⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ x ∂volume.restrict (repairBall γ), ∀ ξ : PDE.Vec d,
      κ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul
        ((RepairCtx.ofRun p (good p kit run) run ω).aNew n x) ξ) :=
    unit_coeff_coercive hrep hρ hskew hcoer hWb hWm
  refine ⟨hR, κ, M, hκ, ham, hM, hell, fun i => ?_⟩
  have he : MemLp (fun x => (RepairCtx.ofRun p (good p kit run) run ω).eNew n x i) (2 * d : ℕ)
      (volume.restrict (repairBall γ)) :=
    unit_residual_memLp hω.1 hrep hδ hδ1 hclose _ (hω.2.2 _) hWb hWm i
  refine he.of_le_mul (c := 1)
    (hθc.aestronglyMeasurable.restrict.mul he.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  change ‖(RepairCtx.ofRun p (good p kit run) run ω).theta n γ x *
    (RepairCtx.ofRun p (good p kit run) run ω).eNew n x i‖ ≤ 1 * ‖_‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hθ1 x) (norm_nonneg _)

end IsotropicDrift.Construction

end
