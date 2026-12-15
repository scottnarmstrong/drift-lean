/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Construction.InstallEarly
import IsotropicDrift.Foundations.RunObligations.InstallGlue
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.RepairConseq.NewGeneration
import IsotropicDrift.Proofs.Unit.InstallCongr

/-!
# Existence and uniqueness of installation, from the statements they use (Section 6, Section 13)

Both results are conditional. Their hypotheses are statements as written:
`unit_trace_solution`, `installation_sweep_input` and, for existence only, `repair_cutoffs_sweep`. The statements are used in the form which assumes the induction
hypothesis at every date `i ≤ n`.

Uniqueness: two witnesses of one admitted group solve the same unit-trace problem, so their
solutions and gradients agree a.e. The sweep operator is determined on admissible inputs, hence
the installed pairs agree (`RepairCtx.installRel_eq_of_group_agreement`).

Existence: the unit-trace solutions and the weak gradients of the cutoffs form witnesses, the
sweep primitives have `W^{1,2d}` regularity, and the corrections glue
(`RepairCtx.exists_install_representative`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The shell constant exceeds any fixed threshold for all large enough constants. -/
private theorem instuniq_eventually_cShell (cS : ℝ) :
    EventuallyDim d fun K _ => cS ≤ K.cShell := by
  unfold EventuallyDim
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => ?_
  filter_upwards [eventually_ge_atTop cS] with c hc
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  intro K _ _ _ hK _ _ _ _ _
  exact hK ▸ hc

private theorem instuniq_eventuallyDim_mono
    {Φ Ψ : DimensionalConstants d → ExtraConstants d → Prop} (h : EventuallyDim d Φ)
    (f : ∀ K E, Φ K E → Ψ K E) : EventuallyDim d Ψ := by
  unfold EventuallyDim at h ⊢
  iterate 8
    filter_upwards [h] with _ h
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈
  exact f K E (h K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈)

/-- Add to the construction prefix a deterministic statement about the parameters, a statement
about the scales which depends on the kit constants, and a lower bound on the shell constant. -/
private theorem instuniq_prefix
    {Ψ Ψ' : ConstructionParams d → Kit d → ∀ {Ω : Type},
      [MeasurableSpace Ω] → Measure Ω → (Ω → Realization d) → Prop}
    {Q : ConstructionParams d → Prop}
    {Φ : KitConstants d → ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (cS : ℝ) (h : ForConstructionsK Ψ) (hQ : ForParameters Q)
    (hΦ : ∀ κ, ForHierarchyScales d (Φ κ))
    (himp : ∀ (κ : KitConstants d) (p : ConstructionParams d) (kit : Kit d) {Ω : Type}
      [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Realization d),
      KitSpec κ p kit → Φ κ p.K p.α p.S → cS ≤ p.K.cShell → Q p → Ψ p kit P X →
        Ψ' p kit P X) :
    ForConstructionsK Ψ' := by
  intro κ
  have hQ' : EventuallyDim d _ := hQ
  have hΦ' : EventuallyDim d _ := hΦ κ
  refine instuniq_eventuallyDim_mono
    ((h κ).and (hQ'.and (hΦ'.and (instuniq_eventually_cShell cS)))) ?_
  intro K E ⟨h, hQ, hΦ, hc⟩ α hα hαd
  have h' := (h α hα hαd).and ((hQ α hα hαd).and (hΦ α hα hαd))
  unfold EventuallyScales at h' ⊢
  filter_upwards [h'] with m h'
  filter_upwards [h'] with η h'
  intro S hS Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit
  obtain ⟨h, hQ, hΦ⟩ := h' S hS
  exact himp κ ⟨K, E, α, S, η, Lam⟩ kit P (realize a bs) hkit hΦ hc
    (hQ Lam hLam hLamη)
    (h Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit)

/-- `install_unique` (Section 6, Section 13) from the statements `unit_trace_solution` and `installation_sweep_input`. -/
theorem install_unique_of_inputs (hd : 3 ≤ d)
    (h_unit_trace_solution :
      ∃ cS : ℝ, 2 ≤ cS ∧ ∃ C : ℝ,
      ForConstructionsK (d := d) fun p kit _ _ P X =>
        cS ≤ p.K.cShell → ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
          (∀ i ≤ n, InductionHypothesis p kit P X run i) →
          (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          ∀ γ ∈ c.admitted n,
            (∃ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
                c.IsUnitSolution n γ u du ∧ ContinuousOn u (repairBall γ) ∧
                IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du) ∧
            (∀ (u u' : PDE.Vec d → ℝ) (du du' : PDE.Vec d → PDE.Vec d),
                c.IsUnitSolution n γ u du → c.IsUnitSolution n γ u' du' →
                (∀ᵐ x ∂(volume.restrict (repairBall γ)), u x = u' x) ∧
                  ∀ᵐ x ∂(volume.restrict (repairBall γ)), du x = du' x) ∧
            ∀ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
              c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
              IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du ∧
              (∀ x ∈ repairBall γ, 0 < u x) ∧
              (∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ,
                    closedEBall co.center (3.5 * co.radius),
                ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
                  u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) ∧
              (∀ x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius),
                |u x - 1| ≤ C * c.profile n γ x ∧
                  c.profile n γ x ≤ C * p.S.r n ^ (-(0.19 * p.K.tau p.α))))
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
            c.gAll n w x = 1 ∧ c.hAddAll kit n w x = 0) :
    ForConstructionsK (d := d) fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ next next' : FieldPair d, c.InstallRel kit n next → c.InstallRel kit n next' →
          next.rho = next'.rho ∧ next.h = next'.h ∧
          next.drho =ᵐ[volume] next'.drho ∧
          ∀ i j, next.dh i j =ᵐ[volume] next'.dh i j := by
  obtain ⟨cS, -, C, hunit⟩ := h_unit_trace_solution
  refine instuniq_prefix cS (hunit.and h_installation_sweep_input) new_generation
    (harnack_kit_standing hd) ?_
  intro κ p kit Ω _ P X hkit hstand hcS hnew ⟨hunit, hsweep⟩ run n hn hrun hS hupd ω hω c hc
    next next' hnext hnext'
  subst hc
  have hH := (hS n le_rfl).h2 ω hω
  have hadm := (hnew (RepairCtx.ofRun p (good p kit run) run ω) rfl n hn hH.1 hH.2).1
  have hinput := (hsweep run n hn hrun hS hupd ω hω).1
  refine RepairCtx.installRel_eq_of_group_agreement
    (RepairCtx.ofRun p (good p kit run) run ω) kit n hd (hstand p.E p.η p.Lam)
    hkit.2.2.2.2.2.1 ⟨hn, _, hadm, ⟨7, by decide⟩, by decide, ⟨6, by decide⟩, rfl, rfl, rfl⟩
    (fun γ hγ w hw => ((hinput γ hγ).2 w hw).1) ?_ hnext hnext'
  intro γ hγ w w' hw hw'
  exact (hunit hcS run n hn hrun hS hupd ω hω _ rfl γ hγ).2.1 w.u w'.u w.du w'.du hw.1 hw'.1

/-- An installation exists (Section 13, Definition `d.install`), from the statements
`unit_trace_solution`, `installation_sweep_input` and `repair_cutoffs_sweep`. The stage
`n` is arbitrary: before output stage nine no group is admitted. -/
theorem exists_install_of_inputs (hd : 3 ≤ d)
    (h_unit_trace_solution :
      ∃ cS : ℝ, 2 ≤ cS ∧ ∃ C : ℝ,
      ForConstructionsK (d := d) fun p kit _ _ P X =>
        cS ≤ p.K.cShell → ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
          (∀ i ≤ n, InductionHypothesis p kit P X run i) →
          (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          ∀ γ ∈ c.admitted n,
            (∃ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
                c.IsUnitSolution n γ u du ∧ ContinuousOn u (repairBall γ) ∧
                IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du) ∧
            (∀ (u u' : PDE.Vec d → ℝ) (du du' : PDE.Vec d → PDE.Vec d),
                c.IsUnitSolution n γ u du → c.IsUnitSolution n γ u' du' →
                (∀ᵐ x ∂(volume.restrict (repairBall γ)), u x = u' x) ∧
                  ∀ᵐ x ∂(volume.restrict (repairBall γ)), du x = du' x) ∧
            ∀ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
              c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
              IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du ∧
              (∀ x ∈ repairBall γ, 0 < u x) ∧
              (∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ,
                    closedEBall co.center (3.5 * co.radius),
                ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
                  u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) ∧
              (∀ x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius),
                |u x - 1| ≤ C * c.profile n γ x ∧
                  c.profile n γ x ≤ C * p.S.r n ^ (-(0.19 * p.K.tau p.α))))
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
    ForConstructionsK (d := d) fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          ∃ next : FieldPair d, c.InstallRel kit n next := by
  obtain ⟨cS, -, C, hunit⟩ := h_unit_trace_solution
  refine instuniq_prefix cS (hunit.and h_installation_sweep_input) h_repair_cutoffs_sweep
    (harnack_kit_standing hd) ?_
  intro κ p kit Ω _ P X hkit hstand hcS hcut ⟨hunit, hsweep⟩ run n hrun hS hupd ω hω c hc
  subst hc
  have hup : ((RepairCtx.ofRun p (good p kit run) run ω).upd n).IsRepresentative :=
    (hupd ω hω).1
  by_cases hn : n < 8
  · exact ⟨_, RepairCtx.installRel_of_lt_eight _ kit hn hup⟩
  replace hn : 8 ≤ n := Nat.le_of_not_lt hn
  have hH := (hS n le_rfl).h2 ω hω
  have hgeom := hcut (RepairCtx.ofRun p (good p kit run) run ω) rfl n hn hH.1 hH.2
  have hinput := (hsweep run n hn hrun hS hupd ω hω).1
  have hex : ∀ γ : GroupBall d, ∃ w : InstallWitness d,
      γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n →
        (RepairCtx.ofRun p (good p kit run) run ω).IsWitness n γ w := by
    intro γ
    by_cases hγ : γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n
    · obtain ⟨u, du, hu, hcont, hsob⟩ :=
        (hunit hcS run n hn hrun hS hupd ω hω _ rfl γ hγ).1
      obtain ⟨dz, hdz, hweak⟩ := (hinput γ hγ).1
      exact ⟨⟨u, du, dz⟩, fun _ => ⟨hu, hcont, hsob, hdz, hweak⟩⟩
    · exact ⟨⟨0, 0, 0⟩, fun h => absurd h hγ⟩
  choose w hw using hex
  have hprim : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n, ∃ DP,
      IsW1pMat (2 * d : ℕ) (eBall γ.center (1.50 * γ.radius))
        ((RepairCtx.ofRun p (good p kit run) run ω).pGroup kit n γ (w γ)) DP := by
    intro γ hγ
    have hin := ((hinput γ hγ).2 (w γ) (hw γ hγ)).1
    have hconcl := ((hkit.2.2.2.2.2.1 (hstand p.E p.η p.Lam) n).1 _ _ hgeom.1 _ _ _ _).1 _ hin
    obtain ⟨-, DP, -, -, hP, -⟩ := hconcl
    exact ⟨DP, hP⟩
  obtain ⟨next, -, hnext⟩ := RepairCtx.exists_install_representative
    (RepairCtx.ofRun p (good p kit run) run ω) kit n hd hup w hw
    (fun γ hγ => (hgeom.2 γ hγ).2.1) hprim
  exact ⟨next, hnext⟩

end IsotropicDrift.Construction

end
