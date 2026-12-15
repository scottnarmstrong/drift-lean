/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.LocalRules
import IsotropicDrift.Proofs.Density.CellMoments
import IsotropicDrift.Proofs.Density.Context
import IsotropicDrift.Proofs.Density.Core
import IsotropicDrift.Proofs.Density.Increment
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# Mean density and effective conductivity

Proposition p.density (Section 15) with explicit inputs for the induction, contact,
update and scalar contraction results. The estimate is `Increment.lean`, the limits are
`Core.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Proposition `p.density` (Section 15). -/
theorem mean_density_of_inputs (hd : 3 ≤ d)
    (h_induction : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
          IsRun p kit P X run →
          ∀ n, InductionHypothesis p kit P X run n)
    (h_contact : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
          ∀ j : ℕ, 9 ≤ j → IsRunUpTo p kit P X run j →
          (∀ i ≤ j - 1, InductionHypothesis p kit P X run i) →
          ∀ z : Fin d → ℤ,
            (∀ ω : RealSpace d p.Lam, ω.1 ∈ contactEvent p kit run j z →
              ∃! γ, γ ∈ contactGroups p kit run j z ω.1) ∧
            AEMeasurable (fun ω => contactCores p kit run j z (X ω)) P ∧
            NullMeasurableSet (X ⁻¹' contactEvent p kit run j z) P ∧
            NullMeasurableSet (X ⁻¹' coreHitEvent p kit run j z) P ∧
            ∀ q : ℝ, (p.K.upsilon p.α : ℝ) ≤ q → q ≤ 100 * (j + 1 : ℝ) ^ 2 * p.K.upsilon p.α →
              ∫⁻ ω, (X ⁻¹' contactEvent p kit run j z).indicator
                (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
                  (q * (contactCores p kit run j z (X ω) : ℝ)))) ω ∂P ≤
                ENNReal.ofReal (2 * p.S.r (j - 9) ^
                  (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))))
    (h_update_a : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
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
    (h_contraction_step_sigma : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
          ∀ n, IsRunUpTo p kit P X run n →
          InductionHypothesis p kit P X run n →
          IsStepReferenceScalar p P X run n →
          |Real.log (run.sigma (n + 1) / run.sigma n)| ≤ 4 * p.S.eps n ∧
            ((∀ i ≤ n, InductionHypothesis p kit P X run i) →
              |run.sigma (n + 1) - 1| ≤ 2 * p.K.cEff))
    : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      IsRun p kit P X run →
      (∀ n, Integrable (fun ω => ∫ x in triadicCube d 0, (run.state n (X ω)).fields.rho x) P ∧
        1 / 2 ≤ meanDensity P X run n ∧ meanDensity P X run n ≤ 2) ∧
      ∃ ρbar σbar : ℝ, Tendsto (meanDensity P X run) atTop (𝓝 ρbar) ∧
        Tendsto run.sigma atTop (𝓝 σbar) ∧
        1 / 4 ≤ σbar / ρbar ∧ σbar / ρbar ≤ 4 ∧
        ∀ n, |meanDensity P X run n - ρbar| ≤
              2 * p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α) ∧
          |Real.log (run.sigma n / σbar)| ≤ 8 * p.S.eps n := by
  have hext := forConstructionsK_exterior (d := d) hd
  refine ((((h_induction.and h_contact).and h_update_a).and h_contraction_step_sigma).and
    ((forConstructionsK_context hd).and hext)).mono ?_
  intro p kit Ω _ P X h run hrun
  obtain ⟨⟨⟨⟨hind, hcont⟩, hupd⟩, hsig⟩, ⟨hprob, ⟨a, bs, henv, rfl, hreal⟩, hsc⟩, hex⟩ := h
  have hI : ∀ n, InductionHypothesis p kit P (realize a bs) run n := hind run hrun
  have hmeas := fun n => aemeasurable_cell_density henv hreal (hI n)
  have hvol : ∀ n ω, InRealizationSpace p.Lam ω → 0 < volume (Vext p (run.state n ω).labels) :=
    fun n ω hω => hex n _ ((hI n).h2 ω hω).1
  have hupd' : ∀ n ω, InRealizationSpace p.Lam ω → ∃ A B : ℝ,
      (∀ x, |(run.upd n ω).rho x / (run.state n ω).fields.rho x - 1| ≤ A) ∧
      (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels →
        OpNormLe ((run.upd n ω).h x -
          ((run.upd n ω).rho x / (run.state n ω).fields.rho x) • (run.state n ω).fields.h x) B) ∧
      A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n := by
    intro n ω hω
    obtain ⟨_, _, _, _, hAB, _, _⟩ := (hupd run n (hrun.upTo n) (fun i _ => hI i)
      (fun ω hω => (hrun.step n ω hω).1)).2.2.2 ω hω
    exact hAB
  have hcon : ∀ j : ℕ, 9 ≤ j →
      NullMeasurableSet ((realize a bs) ⁻¹' contactEvent p kit run j 0) P ∧
      ∀ q : ℝ, (p.K.upsilon p.α : ℝ) ≤ q → q ≤ 100 * (j + 1 : ℝ) ^ 2 * p.K.upsilon p.α →
        ∫⁻ ω, ((realize a bs) ⁻¹' contactEvent p kit run j 0).indicator
          (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
            (q * (contactCores p kit run j 0 (realize a bs ω) : ℝ)))) ω ∂P ≤
          ENNReal.ofReal (2 * p.S.r (j - 9) ^
            (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))) := by
    intro j hj
    obtain ⟨_, _, hnull, _, hint⟩ := hcont run j hj (hrun.upTo j) (fun i _ => hI i) 0
    exact ⟨hnull, hint⟩
  have hσ : ∀ n, |Real.log (run.sigma (n + 1) / run.sigma n)| ≤ 4 * p.S.eps n :=
    fun n => (hsig run n (hrun.upTo n) (hI n) (hrun.sigma_succ n)).1
  exact mean_density_core hrun hI hsc hmeas
    (mean_step_le hd hrun hI hsc hmeas hvol hupd' hcon) hσ

end IsotropicDrift.Construction

end
