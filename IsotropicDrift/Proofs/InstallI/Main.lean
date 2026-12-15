/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.InstallI.Core
import IsotropicDrift.Proofs.InstallI.Geometry
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.UpdateSteps.Sobolev
import IsotropicDrift.Proofs.Excess.PrefixAlgebra

/-!
# Proposition `p.install`(i) from the statements it uses (Section 4, proof Section 13)

`installed_fields_i_of_inputs` is the first four conjuncts of the statement `installed_fields`
, with the prefix and the quantifiers of the statement, under the
statements `unit_trace_solution`, `installation_sweep_input` and `repair_cutoffs_sweep`, each as
written. The statement `update_a` is not used: the representatives are those of `IsRunUpTo`
and the product rule needs no positivity of `ρ'`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private def AtScales (d : ℕ)
    (Φ : ∀ (K : DimensionalConstants d), ExtraConstants d → ∀ α : ℝ,
      ScaleParameters K α → ℝ → Prop) : Prop :=
  EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    EventuallyScales (K := K) (α := α) fun S η => Φ K E α S η

private theorem AtScales.and
    {Φ Ψ : ∀ (K : DimensionalConstants d), ExtraConstants d → ∀ α : ℝ,
      ScaleParameters K α → ℝ → Prop} (h : AtScales d Φ) (h' : AtScales d Ψ) :
    AtScales d fun K E α S η => Φ K E α S η ∧ Ψ K E α S η :=
  eventuallyDim_mono (fun _ _ h α hα hαd =>
    eventuallyScales_and (h.1 α hα hαd) (h.2 α hα hαd)) (eventuallyDim_and h h')

/-- **Proposition `p.install`(i)** (Section 4, proof Section 13): the first four conjuncts of the
statement `installed_fields`, from the statements `unit_trace_solution`, `installation_sweep_input` and
`repair_cutoffs_sweep`. -/
theorem installed_fields_i_of_inputs (hd : 3 ≤ d)
    (h_unit : ∃ cS : ℝ, 2 ≤ cS ∧ ∃ C : ℝ,
      ForConstructionsK fun p kit _ _ P X =>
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
              (∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius),
                ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
                  u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) ∧
              (∀ x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius),
                |u x - 1| ≤ C * c.profile n γ x ∧
                  c.profile n γ x ≤ C * p.S.r n ^ (-(0.19 * p.K.tau p.α))))
    (h_sweep : ForConstructionsK fun p kit _ _ P X =>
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
    (h_cutoffs : ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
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
    ForConstructionsKC fun _ p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          (IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
              (run.state (n + 1) ω).fields.drho ∧
            ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.state (n + 1) ω).fields.h x i j)
              ((run.state (n + 1) ω).fields.dh i j)) ∧
          (∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume.restrict (repairBall γ)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x =
              (c.gGroup n γ (w γ) x - c.zeta n γ x * (w γ).u x * c.theta n γ x) • c.eNew n x +
                c.rGroup kit n γ (w γ) x) ∧
          (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = c.eNew n x) ∧
          (∀ᵐ x ∂(volume.restrict (c.newRegion n)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0) := by
  obtain ⟨cS, _, Cu, hunit⟩ := h_unit
  intro κ
  refine ⟨0, ?_⟩
  have hstand : AtScales d fun K _ α S _ => ∀ (E : ExtraConstants d) (η Λ : ℝ),
      κ.Standing (⟨K, E, α, S, η, Λ⟩ : ConstructionParams d) := harnack_kit_standing hd κ
  have hrepair : AtScales d _ := h_cutoffs
  have hgeo : AtScales d _ := install_new_region_geometry hd
  have hshell : AtScales d fun K _ _ _ _ => K.cEff ≤ 1 ∧ cS ≤ K.cShell :=
    eventuallyDim_mono (fun _ _ h _ _ _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ _ _ => h) (eventuallyDim_of_cEff_cShell (d := d) one_pos)
  have hu : AtScales d _ := hunit κ
  have hs : AtScales d _ := h_sweep κ
  have hall := hstand.and (hrepair.and (hgeo.and (hshell.and (hu.and hs))))
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_) hall
  refine eventuallyScales_mono (fun S η h => ?_) (h α hα hαd)
  obtain ⟨hst, hrep, hge, ⟨_, hcS⟩, hun, hsw⟩ := h
  intro Lam hLam1 hLam2 Ω _ P _ a bs e1 e2 e3 e4 e5 kit hkit run n hn hrun hIH ω hω c hc w hw
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  subst hc
  have hrepair := hrep Lam hLam1 hLam2
  have hgeom := hge Lam hLam1 hLam2
  have hunit := hun Lam hLam1 hLam2 Ω P a bs e1 e2 e3 e4 e5 kit hkit hcS
  have hsweep := hsw Lam hLam1 hLam2 Ω P a bs e1 e2 e3 e4 e5 kit hkit
  have hRunn : IsRunUpTo p kit P (realize a bs) run n := hrun.restrict (Nat.le_succ n)
  have hupd : ∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω :=
    fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1
  have hH := ((hIH n le_rfl).h2 ω hω)
  have hrep' := hrepair (RepairCtx.ofRun p (good p kit run) run ω) rfl n hn hH.1 hH.2
  have hs' := (hrun.step n (Nat.lt_succ_self n) ω hω).2.2.2
  have hUpd := hrun.upd_representative n (Nat.lt_succ_self n) ω
  have hnext := hrun.state_representative (n + 1) le_rfl ω
  have hres := (RepairCtx.ofRun p (good p kit run) run ω).installed_residuals hd kit n
    (hst E η Lam) hkit.2.2.2.2.2.1 hrep'.1 
    (fun γ hγ w' hw' => (((hsweep run n hn hRunn hIH hupd ω hω).1 γ hγ).2 w' hw').1)
    (fun γ hγ w₁ w₂ h₁ h₂ => ((hunit run n hn hRunn hIH hupd ω hω _ rfl γ hγ).2.1 w₁.u w₂.u w₁.du
      w₂.du h₁.1 h₂.1))
    (fun γ hγ => ⟨(hrep'.2 γ hγ).1, (hrep'.2 γ hγ).2.1⟩) (hgeom _ rfl n hn hH.1 hH.2)
    hUpd hnext hs' w hw
  exact ⟨hnext.isW1pLocWithGrad, hres.1, hres.2.1, hres.2.2⟩

end IsotropicDrift.Construction

end
