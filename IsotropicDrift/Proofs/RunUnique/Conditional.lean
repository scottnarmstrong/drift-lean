/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.RunUnique.Induction
import IsotropicDrift.Proofs.RunUnique.Install
import IsotropicDrift.Proofs.Harnack.Standing

/-!
# Uniqueness of runs, from the statements it uses (Section 6, Section 13)

Besides `update_exists_unique`,
`install_unique` and `induction`, this theorem takes the statements `installation_sweep_input` and `repair_cutoffs_sweep`. They give
the admissibility of the sweep data, which is what carries an installation across the null
sets on which the weak gradients of two updates differ. All five hypotheses are the statement
statements as written.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The common eventual part of the parameter prefixes. -/
private def AtScales (d : ℕ)
    (Φ : ∀ (K : DimensionalConstants d), ExtraConstants d → ∀ α : ℝ,
      ScaleParameters K α → ℝ → Prop) : Prop :=
  EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    EventuallyScales (K := K) (α := α) fun S η => Φ K E α S η

private theorem AtScales.and
    {Φ Ψ : ∀ (K : DimensionalConstants d), ExtraConstants d → ∀ α : ℝ,
      ScaleParameters K α → ℝ → Prop} (h : AtScales d Φ) (h' : AtScales d Ψ) :
    AtScales d fun K E α S η => Φ K E α S η ∧ Ψ K E α S η := by
  unfold AtScales EventuallyDim EventuallyScales at h h' ⊢
  filter_upwards [h, h'] with γA h h'
  filter_upwards [h, h'] with cEff h h'
  filter_upwards [h, h'] with rSep h h'
  filter_upwards [h, h'] with cShell h h'
  filter_upwards [h, h'] with cB h h'
  filter_upwards [h, h'] with cCap h h'
  filter_upwards [h, h'] with cDep h h'
  filter_upwards [h, h'] with c0 h h'
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize h K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize h' K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [h, h'] with m h h'
  filter_upwards [h, h'] with η h h'
  intro S hm
  exact ⟨h S hm, h' S hm⟩

private theorem AtScales.mono
    {Φ Ψ : ∀ (K : DimensionalConstants d), ExtraConstants d → ∀ α : ℝ,
      ScaleParameters K α → ℝ → Prop} (h : AtScales d Φ)
    (f : ∀ K E α S η, Φ K E α S η → Ψ K E α S η) : AtScales d Ψ := by
  unfold AtScales EventuallyDim EventuallyScales at h ⊢
  filter_upwards [h] with γA h
  filter_upwards [h] with cEff h
  filter_upwards [h] with rSep h
  filter_upwards [h] with cShell h
  filter_upwards [h] with cB h
  filter_upwards [h] with cCap h
  filter_upwards [h] with cDep h
  filter_upwards [h] with c0 h
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize h K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [h] with m h
  filter_upwards [h] with η h
  intro S hm
  exact f K E α S η (h S hm)

/-- `run_unique` from the statements `update_exists_unique`, `install_unique`, `induction`,
`installation_sweep_input` and `repair_cutoffs_sweep` (Section 6, Section 13). -/
theorem run_unique_of_inputs_and_sweep (hd : 3 ≤ d)
    (h_update_exists_unique :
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
    (h_install_unique :
      ForConstructionsK (d := d) fun p kit _ _ P X =>
        ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
          (∀ i ≤ n, InductionHypothesis p kit P X run i) →
          (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          ∀ next next' : FieldPair d, c.InstallRel kit n next → c.InstallRel kit n next' →
            next.rho = next'.rho ∧ next.h = next'.h ∧
            next.drho =ᵐ[volume] next'.drho ∧
            ∀ i j, next.dh i j =ᵐ[volume] next'.dh i j)
    (h_induction :
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        IsRun p kit P X run →
        ∀ n, InductionHypothesis p kit P X run n)
    (h_installation_sweep_input :
      ForConstructionsK (d := d) fun p kit _ _ P X =>
        ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let Us := dilatedBalls p n (c.nextLabels n) ⟨6, by decide⟩
        let Vs := dilatedBalls p n (c.nextLabels n) ⟨7, by decide⟩
        (∀ γ ∈ c.admitted n,
          (∃ Dζ, VecMemLp ⊤ Set.univ Dζ ∧ PDE.HasWeakGradientOn Set.univ (c.zeta n γ) Dζ) ∧
          ∀ w, c.IsWitness n γ w →
            let J := c.current n γ w
            let dom := SweepDomain.inward (1.8 * γ.radius)
            SweepInput Us Vs γ.center (1.50 * γ.radius) dom
              (activeUnion Us Vs γ.center (1.50 * γ.radius) dom J) J ∧
            (∀ᵐ x ∂volume, PDE.vecEuclideanNorm (w.dzeta x) ≤ (0.21 * γ.radius)⁻¹) ∧
            ∀ β ∈ (c.st n).labels,
              ∀ᵐ x ∂volume.restrict (eBall β.center (4 * (cRad d * β.radius))), w.dzeta x = 0) ∧
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          ∀ x, (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
            c.gAll n w x = 1 ∧ c.hAddAll kit n w x = 0)
    (h_repair_cutoffs_sweep :
      ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
        ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
          LabelCountFive p.S (c.st n).labels →
        let Us := dilatedBalls p n (c.nextLabels n) ⟨6, by decide⟩
        let Vs := dilatedBalls p n (c.nextLabels n) ⟨7, by decide⟩
        IsIncreasingPairBalls p n Us Vs ∧
        ∀ γ ∈ c.admitted n,
          let R := γ.radius
          let support := closedEBall γ.center (1.49 * R)
          (∀ x ∈ eBall γ.center (1.26 * R), c.zeta n γ x = 1) ∧
          tsupport (c.zeta n γ) ⊆ support ∧
          (∃ Dζ, VecMemLp ⊤ Set.univ Dζ ∧ PDE.HasWeakGradientOn Set.univ (c.zeta n γ) Dζ ∧
            (∀ᵐ x ∂volume, PDE.vecEuclideanNorm (Dζ x) ≤ 1 / (0.21 * R)) ∧
            ∀ β ∈ (c.st n).labels,
              Dζ =ᵐ[volume.restrict (eBall β.center (4 * (cRad d * β.radius)))] 0) ∧
          (∀ (kit : Kit d) (w : InstallWitness d), ∀ x ∉ support,
            c.gGroup n γ w x = 1 ∧ c.haddGroup kit n γ w x = 0) ∧
          ∀ x ∈ ballsSet Vs ∩ closure (eBall γ.center (1.50 * R)),
            connectedComponentIn (ballsSet Vs) x ⊆ eBall γ.center (1.51 * R)) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run run' : Run d,
      IsRun p kit P X run → IsRun p kit P X run' →
      run.sigma = run'.sigma ∧ ∀ n ω, InRealizationSpace p.Lam ω →
        (run.state n ω).labels = (run'.state n ω).labels ∧
        (run.state n ω).pending = (run'.state n ω).pending ∧
        (run.state n ω).fields.rho = (run'.state n ω).fields.rho ∧
        (run.state n ω).fields.h = (run'.state n ω).fields.h ∧
        (run.state n ω).fields.drho =ᵐ[volume] (run'.state n ω).fields.drho ∧
        (∀ i j, (run.state n ω).fields.dh i j =ᵐ[volume] (run'.state n ω).fields.dh i j) ∧
        (run.upd n ω).rho = (run'.upd n ω).rho ∧
        (run.upd n ω).h = (run'.upd n ω).h ∧
        (run.upd n ω).drho =ᵐ[volume] (run'.upd n ω).drho ∧
        (∀ i j, (run.upd n ω).dh i j =ᵐ[volume] (run'.upd n ω).dh i j) := by
  intro κ
  have hstand : AtScales d fun K _ α S _ => ∀ (E : ExtraConstants d) (η Λ : ℝ),
      κ.Standing (⟨K, E, α, S, η, Λ⟩ : ConstructionParams d) := harnack_kit_standing hd κ
  have hrepair : AtScales d _ := h_repair_cutoffs_sweep
  have hupdate : AtScales d _ := h_update_exists_unique κ
  have hinstall : AtScales d _ := h_install_unique κ
  have hind : AtScales d _ := h_induction κ
  have hsweep : AtScales d _ := h_installation_sweep_input κ
  refine AtScales.mono (((((hstand.and hrepair).and hupdate).and hinstall).and hind).and
    hsweep) ?_
  intro K E α S η ⟨⟨⟨⟨⟨hstand, hrepair⟩, hupdate⟩, hinstall⟩, hind⟩, hsweep⟩ Lam hLam hLamη
    Ω _ P _ a bs henv hstat hell hscale hsym kit hkit run run' hrun hrun'
  have hrepair := hrepair Lam hLam hLamη
  have hupdate := hupdate Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hinstall := hinstall Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hind := hind Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hsweep := hsweep Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hS := hind run hrun
  refine run_unique_of_installTransfer hd hrun hrun' hS (hupdate run) (hinstall run) ?_
  intro n hn ω hω c' hp hω' hst hu hadm next hnext
  have hH := (hS n).h2 ω hω
  let q : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hpair := (hrepair (RepairCtx.ofRun q (good q kit run) run ω) rfl n hn hH.1 hH.2).1
  have hinput := (hsweep run n hn (hrun.upTo n) (fun i _ => hS i)
    (fun ω hω => (hrun.step n ω hω).1) ω hω).1
  exact RepairCtx.installRel_of_aeEq (RepairCtx.ofRun q (good q kit run) run ω) c' kit n hp
    hω' hst hu hadm (hstand E η Lam) hkit.2.2.2.2.2.1 hpair
    (fun γ hγ w hw => ((hinput γ hγ).2 w hw).1) hnext

end IsotropicDrift.Construction

end
