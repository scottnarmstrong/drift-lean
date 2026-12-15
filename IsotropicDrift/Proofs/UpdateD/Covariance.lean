/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Events
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.ContrLocality.Main
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# `p.update`(d), covariance of the stage test (Section 11)

`𝒯_n = Contr_n ∩ ⋂_ν 𝒯^sub_{n,ν}`: covariance of an intersection of covariant families is covariance
of each. The contraction test is covariant (`contrTest_measurable_covariant`); the covariance of
the substep tests is an input.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

theorem isCovariantEvents_and {E₁ E₂ : (Fin d → ℤ) → Realization d → Prop}
    (h₁ : IsCovariantEvents E₁) (h₂ : IsCovariantEvents E₂) :
    IsCovariantEvents (fun z ω => E₁ z ω ∧ E₂ z ω) :=
  ⟨fun z y ω => and_congr (h₁.1 z y ω) (h₂.1 z y ω),
    fun R hR y y' hy ω => and_congr (h₁.2 R hR y y' hy ω) (h₂.2 R hR y y' hy ω)⟩

theorem isCovariantEvents_congr {E₁ E₂ : (Fin d → ℤ) → Realization d → Prop}
    (h : ∀ z ω, E₁ z ω ↔ E₂ z ω) (h₁ : IsCovariantEvents E₁) : IsCovariantEvents E₂ :=
  ⟨fun z y ω => (h _ _).symm.trans ((h₁.1 z y ω).trans (h _ _)),
    fun R hR y y' hy ω => (h _ _).symm.trans ((h₁.2 R hR y y' hy ω).trans (h _ _))⟩

/-- **Covariance of the stage test**, from the covariance of the substep tests (the clauses
`IsCovariantEvents` of `update_d`). -/
theorem update_d_cov_of_inputs (hd : 3 ≤ d)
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
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (stageTest p kit run n)) := by
  refine ((contrTest_measurable_covariant hd).and hsubcov).mono ?_
  intro p kit Ω _ P X ⟨hc, hs⟩ run n hrun hind hsref hupd
  obtain ⟨-, hcov⟩ := hc run n hrun (hind n le_rfl) hsref
  obtain ⟨hs1, hs2⟩ := hs run n hrun hind hsref hupd
  refine ⟨?_, fun hoff => ?_⟩
  · refine isCovariantEvents_congr (E₁ := fun z ω =>
      contrTest p run n (good p kit run n) z ω ∧ (InRealizationSpace p.Lam ω ∧
        ∀ ν < nSub d, substepAt p kit run n ν (fun j (_ : j ≤ n) => good p kit run j) z ω))
      (fun z ω => ?_) (isCovariantEvents_and hcov hs1)
    simp only [stageTest]
    tauto
  · exact isCovariantEvents_and hcov (hs2 hoff)

end IsotropicDrift.UpdateD

end
