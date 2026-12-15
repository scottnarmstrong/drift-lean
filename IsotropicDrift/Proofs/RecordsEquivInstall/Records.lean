/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RecordsEquivInstall.MainShift
import IsotropicDrift.Proofs.RecordsEquivInstall.MainPerm
import IsotropicDrift.Proofs.UnitClose.Run
import IsotropicDrift.Proofs.SweepInstall.Input
import IsotropicDrift.Proofs.SweepInstall.CutoffsSweep
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.Probability.GoodEvent

/-!
# `p.records`(v), equivariance of the repair, from `p.update`(a) (Section 13)

`records_equivariant_of_update_a` and `records_perm_equivariant_of_update_a` are the statements
`records_equivariant` and `records_perm_equivariant`, from the single
hypothesis `update_a` (statement text with prefix). The consequences of the statements `unit_trace_solution`,
`installation_sweep_input`, `repair_cutoffs_sweep` and `install_unique` used here are the library
`unit_trace_solution_of_update_a`, `installation_sweep_input`, `repair_cutoffs_sweep` and
`install_unique_of_update_a`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem recinst_eventuallyDim_mono
    {Φ Ψ : DimensionalConstants d → ExtraConstants d → Prop} (h : EventuallyDim d Φ)
    (f : ∀ K E, Φ K E → Ψ K E) : EventuallyDim d Ψ := by
  unfold EventuallyDim at h ⊢
  iterate 8
    filter_upwards [h] with _ h
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈
  exact f K E (h K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈)

/-- Add to the construction prefix a deterministic statement about the parameters and a statement
about the scales which depends on the kit constants. -/
private theorem recinst_prefix
    {Ψ Ψ' : ConstructionParams d → Kit d → ∀ {Ω : Type},
      [MeasurableSpace Ω] → Measure Ω → (Ω → Realization d) → Prop}
    {Q : ConstructionParams d → Prop}
    {Φ : KitConstants d → ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ForConstructionsK Ψ) (hQ : ForParameters Q)
    (hΦ : ∀ κ, ForHierarchyScales d (Φ κ))
    (himp : ∀ (κ : KitConstants d) (p : ConstructionParams d) (kit : Kit d) {Ω : Type}
      [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Realization d),
      KitSpec κ p kit → Φ κ p.K p.α p.S → Q p → Ψ p kit P X → Ψ' p kit P X) :
    ForConstructionsK Ψ' := by
  intro κ
  have hQ' : EventuallyDim d _ := hQ
  have hΦ' : EventuallyDim d _ := hΦ κ
  refine recinst_eventuallyDim_mono ((h κ).and (hQ'.and hΦ')) ?_
  intro K E ⟨h, hQ, hΦ⟩ α hα hαd
  have h' := (h α hα hαd).and ((hQ α hα hαd).and (hΦ α hα hαd))
  unfold EventuallyScales at h' ⊢
  filter_upwards [h'] with m h'
  filter_upwards [h'] with η h'
  intro S hS Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit
  obtain ⟨h, hQ, hΦ⟩ := h' S hS
  exact himp κ ⟨K, E, α, S, η, Lam⟩ kit P (realize a bs) hkit hΦ
    (hQ Lam hLam hLamη)
    (h Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit)

/-- **`p.records`(v), translations** (Section 4, Section 13), from `update_a` (statement text). -/
theorem records_equivariant_of_update_a (hd : 3 ≤ d)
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
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsShiftCovariantState (run.state (n + 1)) ∧
      ∀ (ω : Realization d) (z : Fin d → ℤ),
        InRealizationSpace p.Lam ω → InRealizationSpace p.Lam (ω.shift z) →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let cz := RepairCtx.ofRun p (good p kit run) run (ω.shift z)
        let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
        cz.newLabels n = (output.shift z).labels ∧ cz.pendingNext n = (output.shift z).pending ∧
        ∀ next next' : FieldPair d, c.InstallRel kit n next → cz.InstallRel kit n next' →
          (next'.rho =ᵐ[volume] (next.shift z).rho) ∧
          (next'.h =ᵐ[volume] (next.shift z).h) := by
  refine recinst_prefix ((h_update_a.and (install_unique_of_update_a hd h_update_a)).and
    (installation_sweep_input hd)) repair_cutoffs_sweep (Φ := fun κ K α S => ∀ (X : ExtraConstants d)
      (η Λ : ℝ), κ.Standing (⟨K, X, α, S, η, Λ⟩ : ConstructionParams d))
    (fun κ => harnack_kit_standing hd κ) ?_
  intro κ p kit Ω _ P X hkit hstand hQ ⟨⟨hA, hU⟩, hS⟩ run n hrun hI
  have hrunn := hrun.restrict (Nat.le_succ n)
  have hupdn : ∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω :=
    fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1
  refine recequiv_shift_main hd (hstand p.E p.η p.Lam) hkit.2.2.2.2.2.1 hrun hI ?_ ?_ ?_ ?_
  · intro h hh z ω hω
    exact (hA run h (hrun.restrict (by omega)) (fun i hi => hI i (hi.trans hh))
      (fun ω hω => (hrun.step h (by omega) ω hω).1)).2.1 z ω hω
  · intro ω hω hn c hc
    subst hc
    have hH := (hI n le_rfl).h2 ω hω
    exact (hQ _ rfl n hn hH.1 hH.2).1
  · intro ω hω hn c hc γ hγ w hw
    subst hc
    exact (((hS run n hn hrunn hI hupdn ω hω).1 γ hγ).2 w hw).1
  · intro ω hω hn c hc f f' hf hf'
    subst hc
    obtain ⟨h1, h2, -⟩ := hU run n hn hrunn hI hupdn ω hω _ rfl f f' hf hf'
    exact ⟨h1, h2⟩

/-- **`p.records`(v), signed permutations** (Section 4, Section 13), from `update_a` (statement text). -/
theorem records_perm_equivariant_of_update_a (hd : 3 ≤ d)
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
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsPermCovariantState (run.state (n + 1)) ∧
      ∀ (R : PDE.Mat d), Homogenization.IsSignedPermutationMatrix R →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam (ω.perm R) →
          let c := RepairCtx.ofRun p (good p kit run) run ω
          let cR := RepairCtx.ofRun p (good p kit run) run (ω.perm R)
          let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
          cR.newLabels n = (output.perm R).labels ∧ cR.pendingNext n = (output.perm R).pending ∧
          ∀ next next' : FieldPair d, c.InstallRel kit n next → cR.InstallRel kit n next' →
            (next'.rho =ᵐ[volume] (next.perm R).rho) ∧
            (next'.h =ᵐ[volume] (next.perm R).h) := by
  refine recinst_prefix ((h_update_a.and (install_unique_of_update_a hd h_update_a)).and
    (installation_sweep_input hd)) repair_cutoffs_sweep (Φ := fun κ K α S => ∀ (X : ExtraConstants d)
      (η Λ : ℝ), κ.Standing (⟨K, X, α, S, η, Λ⟩ : ConstructionParams d))
    (fun κ => harnack_kit_standing hd κ) ?_
  intro κ p kit Ω _ P X hkit hstand hQ ⟨⟨hA, hU⟩, hS⟩ run n hrun hI
  have hrunn := hrun.restrict (Nat.le_succ n)
  have hupdn : ∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω :=
    fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1
  refine recequiv_perm_main hd (hstand p.E p.η p.Lam) hkit.2.2.2.2.2.1 hrun hI ?_ ?_ ?_ ?_
  · intro h hh R hR ω hω
    exact (hA run h (hrun.restrict (by omega)) (fun i hi => hI i (hi.trans hh))
      (fun ω hω => (hrun.step h (by omega) ω hω).1)).2.2.1 R hR ω hω
  · intro ω hω hn c hc
    subst hc
    have hH := (hI n le_rfl).h2 ω hω
    exact (hQ _ rfl n hn hH.1 hH.2).1
  · intro ω hω hn c hc γ hγ w hw
    subst hc
    exact (((hS run n hn hrunn hI hupdn ω hω).1 γ hγ).2 w hw).1
  · intro ω hω hn c hc f f' hf hf'
    subst hc
    obtain ⟨h1, h2, -⟩ := hU run n hn hrunn hI hupdn ω hω _ rfl f f' hf hf'
    exact ⟨h1, h2⟩

end IsotropicDrift.Construction

end
