/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Frozen.Defs.ShiftField
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import IsotropicDrift.Proofs.Enlargement.ConstructionTheorems
import IsotropicDrift.Proofs.Enlargement.Inclusions
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.InductionStep.Prefix
import IsotropicDrift.Proofs.InstallProfile.Components
import IsotropicDrift.Proofs.InstallProfile.Geometry
import IsotropicDrift.Proofs.InstallProfile.Integrals
import IsotropicDrift.Proofs.InstallProfile.Local
import IsotropicDrift.Proofs.InstallProfile.Norms
import IsotropicDrift.Proofs.InstallProfile.Profile
import IsotropicDrift.Proofs.InstallProfile.ProfileFacts
import IsotropicDrift.Proofs.InstallProfile.ProfileInstance
import IsotropicDrift.Proofs.InstallProfile.SweepData
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.RepairConseq.NewGeneration
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# The profile of the primitive `e.rep.profile`

The estimate of Section 13, in the proof of Proposition `p.install`:
`|u_γ - 1| + |𝐏_γ| ≤ 2^{C(n+10)²} (log r) 𝒫_γ` on `B_{1.49 R_rep}(x_γ) ∖ 𝒰_t`. The norm of
the primitive is the Frobenius norm `matNorm` of `p.sweep`. The constant `C` is chosen after
the fixed kit data and before the dimensional constants.

The hypotheses `h_unit`, `h_sweep`, `h_cutoffs` and `h_update_a` are the statements of
`unit_trace_solution`, `installation_sweep_input`, `repair_cutoffs_sweep` and `update_a`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A real integral of a nonnegative function is bounded by a bound for its lower integral. -/
private theorem installProfile_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) {T : ℝ} (hT : 0 ≤ T)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal T) : ∫ x, f x ∂μ ≤ T := by
  by_cases hi : Integrable f μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf) hi.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hT h
  · rw [integral_undef hi]
    exact hT

/-- Combining statements under the construction prefix with a constant, the new constant and
the conditions on the scales being allowed to depend on the kit constants. -/
private theorem installProfile_KC_of_env
    {Ψ₁ : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      Measure Ω → (Ω → Realization d) → Prop}
    {Ψ₂ Ψ : ℝ → ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      Measure Ω → (Ω → Realization d) → Prop}
    (h₁ : ForConstructionsK Ψ₁) (h₂ : ForConstructionsKC Ψ₂)
    (hstep : ∀ (κ : KitConstants d) (C : ℝ), ∃ C' : ℝ,
      ∃ Φ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop,
        ForHierarchyScales d Φ ∧
        ∀ (p : ConstructionParams d) (kit : Kit d) (Ω : Type) [MeasurableSpace Ω]
          (P : Measure Ω) (X : Ω → Realization d), 1 ≤ p.Lam → KitSpec κ p kit →
          Φ p.K p.α p.S → Ψ₁ p kit P X → Ψ₂ C p kit P X → Ψ C' p kit P X) :
    ForConstructionsKC Ψ := by
  intro κ
  obtain ⟨C, hC⟩ := h₂ κ
  obtain ⟨C', Φ, hΦ, hs⟩ := hstep κ C
  refine ⟨C', ?_⟩
  have h' := ((h₁ κ).and hC).and hΦ
  unfold EventuallyDim at h' ⊢
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  filter_upwards [h'] with _ h'
  intro K a b c e f E g h i α hα hαd
  have h0 := h' K a b c e f E g h i
  have h2 := ((h0.1.1 α hα hαd).and (h0.1.2 α hα hαd)).and (h0.2 α hα hαd)
  unfold EventuallyScales at h2 ⊢
  filter_upwards [h2] with m h2
  filter_upwards [h2] with η h2
  intro S hS Lam hL1 hL2 Ω _ P _ a bs hE hSt hEl hSc hSy kit hk
  exact hs ⟨K, E, α, S, η, Lam⟩ kit Ω P (realize a bs) hL1 hk (h2 S hS).2
    ((h2 S hS).1.1 Lam hL1 hL2 Ω P a bs hE hSt hEl hSc hSy kit hk)
    ((h2 S hS).1.2 Lam hL1 hL2 Ω P a bs hE hSt hEl hSc hSy kit hk)

/-- **The profile of the primitive** `e.rep.profile` (Section 13). -/
theorem rep_profile_of_inputs (hd : 3 ≤ d)

    (h_unit :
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
              (∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius),
                ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
                  u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) ∧
              (∀ x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius),
                |u x - 1| ≤ C * c.profile n γ x ∧
                  c.profile n γ x ≤ C * p.S.r n ^ (-(0.19 * p.K.tau p.α))))
    (h_sweep :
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
    (h_cutoffs :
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
            connectedComponentIn (ballsSet Vs) x ⊆ eBall γ.center (1.51 * R))
    (h_update_a :
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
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
    ForConstructionsKC (d := d) fun C p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ γ ∈ c.admitted n, ∀ w : InstallWitness d, c.IsWitness n γ w →
        ∀ x ∈ eBall γ.center (1.49 * γ.radius),
          x ∉ removedSet p (n + 1) (c.nextLabels n) →
          |w.u x - 1| + matNorm (c.pGroup kit n γ w x) ≤
            C * 2 ^ (C * ((n : ℝ) + 10) ^ 2) * Real.log (p.S.r n) * c.profile n γ x := by
  have hloc := rep_local_bounds_of_inputs hd h_unit h_sweep h_cutoffs h_update_a
  obtain ⟨cS, hcS, Cu, hunit⟩ := h_unit
  obtain ⟨Ks, hKs, hsplitI⟩ := installProfile_split (d := d) hd
  obtain ⟨CL, hcount⟩ := installProfile_shell_count (d := d)
  have hfacts : ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      IsAdmissibleHierarchy p.S (n + 1) (c.nextLabels n) ∧
      (IsIncreasingPairBalls p n (dilatedBalls p n (c.nextLabels n) ⟨6, by decide⟩)
          (dilatedBalls p n (c.nextLabels n) ⟨7, by decide⟩) ∧
        ∀ γ ∈ c.admitted n,
          ∀ x ∈ ballsSet (dilatedBalls p n (c.nextLabels n) 7) ∩
              closure (eBall γ.center (1.50 * γ.radius)),
            connectedComponentIn (ballsSet (dilatedBalls p n (c.nextLabels n) 7)) x ⊆
              eBall γ.center (1.51 * γ.radius)) ∧
      (∀ γ ∈ c.admitted n, ∀ x ∈ ballsSet (dilatedBalls p n (c.nextLabels n) 7),
        connectedComponentIn (ballsSet (dilatedBalls p n (c.nextLabels n) 7)) x ⊆
          eBall γ.center (1.51 * γ.radius) →
        ∃ β : Label d,
          connectedComponentIn (ballsSet (dilatedBalls p n (c.nextLabels n) 7)) x ⊆
            eBall β.center (1.51 * β.radius) ∧
          (β ∈ (c.st n).labels ∨
            ∃ α ∈ γ.ancestry, α.center = β.center ∧ α.radius = β.radius)) ∧
      (∀ γ ∈ c.admitted n, γ.ancestry.Nonempty ∧
        (∀ α ∈ γ.ancestry, 20 * α.radius ≤ γ.radius ∧
          PDE.vecEuclideanNorm (α.center - γ.center) ≤ γ.radius) ∧
        ∀ α ∈ γ.ancestry, ∀ β ∈ γ.ancestry, α ≠ β →
          6 * (α.radius + β.radius) ≤ PDE.vecEuclideanNorm (α.center - β.center)) ∧
      ∀ γ ∈ c.admitted n, 1 ≤ Real.log (p.S.r n) ∧
        1000000 * p.S.r n ^ (-(0.2 * p.K.tau p.α)) ≤ 1 ∧
        ∀ α ∈ γ.ancestry,
          Real.log (8 * γ.radius /
              (1000 * (p.S.r n ^ (-(0.2 * p.K.tau p.α)) * α.radius))) + 1 +
            γ.ancestry.ncard ≤ CL * Real.log (p.S.r n) := by
    refine forParameters_imp₂
      (forParameters_imp₂ (forParameters_imp₂ new_generation h_cutoffs
          (fun p h₁ h₂ => show _ from And.intro h₁ h₂))
        installProfile_component_dichotomy (fun p h₁ h₂ => show _ from And.intro h₁ h₂))
      (forParameters_imp₂ installProfile_group_inclusions hcount
        (fun p h₁ h₂ => show _ from And.intro h₁ h₂)) ?_
    intro p ⟨⟨hnew, hcut⟩, hdich⟩ ⟨hincl, hc'⟩ c hc n hn hH h5
    have hcut' := hcut c hc n hn hH h5
    exact ⟨(hnew c hc n hn hH h5).1, ⟨hcut'.1, fun γ hγ => (hcut'.2 γ hγ).2.2.2.2⟩,
      hdich c hc n hn hH h5, hincl c hc n hn hH h5, hc' c hc n hn hH h5⟩
  have hK := (hunit.and h_sweep).and
    (forConstructionsK_of_forParameters
      (forParameters_imp₂ (installProfile_all_facts (d := d)) hfacts
        (fun p h₁ h₂ => show _ from And.intro h₁ h₂)))
  refine installProfile_KC_of_env hK hloc (fun κ C₀ => ?_)
  let C₁ : ℝ := max C₀ 1
  let A : ℝ := κ.C * (4 * Ks * C₁ * max CL 0)
  refine ⟨max (A + |Cu|) (κ.C + C₁), _, ForHierarchyScales.and
    (ForHierarchyScales.and (harnack_kit_standing hd κ) (enlargement_inclusions (d := d) hd))
    (ForHierarchyScales.and (enlargement_chain (d := d) hd)
      (installProfile_dim_facts (d := d) cS)), ?_⟩
  intro p kit Ω _ P X hL1 hkit hΦ hΨ hlocal run n hn hrun hI hupd ω hω c hc γ hγ w hw x hx
    hxU
  obtain ⟨⟨hstd, hinc⟩, hchain, _, _, hcShell⟩ := hΦ
  obtain ⟨⟨hu, hsw⟩, hF⟩ := hΨ
  have hIn := hI n le_rfl
  have hu' := hu hcShell run n hn hrun hI hupd ω hω c hc γ hγ
  have hlocI := hlocal run n hn hrun hI hupd ω hω c hc γ hγ w hw
  subst hc
  have hsw' := hsw run n hn hrun hI hupd ω hω
  set c : RepairCtx d := RepairCtx.ofRun p (good p kit run) run ω with hcdef
  have hcp : c.p = p := rfl
  have hst : IsAdmissibleHierarchy p.S n (c.st n).labels ∧
      LabelCountFive p.S (c.st n).labels := hIn.h2 ω hω
  obtain ⟨hall, hf⟩ := hF
  obtain ⟨⟨_, _, h20000, _⟩, _, hgroups⟩ := hall c hcp n hn hst.1 hst.2
  obtain ⟨⟨hR, _, _⟩, hfin, hcfin, _, hαs, hcos⟩ := hgroups γ hγ
  obtain ⟨hnext, hcutf, hdich, hincl, hshell⟩ := hf c hcp n hn hst.1 hst.2
  obtain ⟨hne, hαR, hiso⟩ := hincl γ hγ
  obtain ⟨hlog, hsmallr, hcnt⟩ := hshell γ hγ
  have hr : 0 < p.S.r n := by
    unfold ScaleParameters.r
    positivity
  have hcS2 : 2 ≤ p.K.cShell := hcS.trans hcShell
  have hαpos (α : CandBall d) (hα : α ∈ γ.ancestry) : 0 < α.radius := (hαs α hα).1
  have hcor (co : CoreBall d) (hco : co ∈ groupCores γ) : 0 ≤ co.radius := by
    obtain ⟨_, _, h, _⟩ := hcos co hco
    exact h
  have hcosn : ∀ co ∈ groupCores γ, ∃ α ∈ γ.ancestry,
      vecEuclideanNorm (co.center - α.center) ≤ α.radius := by
    intro co hco
    obtain ⟨α, hα, hρ, hsub, _⟩ := hcos co hco
    refine ⟨α, hα, hsub (show vecEuclideanNorm (co.center - co.center) ≤ co.radius from ?_)⟩
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hρ
  have hP : 0 ≤ c.profile n γ x :=
    installProfile_profile_nonneg c n hcfin hfin (show 0 ≤ c.p.K.cShell by
      change 0 ≤ p.K.cShell
      linarith only [hcS2]) hcor (fun α hα => (hαpos α hα).le) x
  -- the removed sets
  let H := c.nextLabels n
  let Us := dilatedBalls p n H ⟨6, by decide⟩
  let Vs := dilatedBalls p n H ⟨7, by decide⟩
  have hUw : ballsSet Us = wSet n H 6 := dilatedSet_eq_wSet p n H 6
  have hVw : ballsSet Vs = wSet n H 7 := dilatedSet_eq_wSet p n H 7
  have hVrem : removedSet p (n + 1) H = wSet n H 7 := (wSet_seven n H).symm
  have hchainw := (hchain n H hnext).2.1
  have h45 : wSet n H 4 ⊆ wSet n H 5 := hchainw 4
  have h56 : wSet n H 5 ⊆ wSet n H 6 := hchainw 5
  have h67 : wSet n H 6 ⊆ wSet n H 7 := hchainw 6
  have hUV : ballsSet Us ⊆ ballsSet Vs := by
    rw [hUw, hVw]
    exact h67
  have hUo : IsOpen (ballsSet Us) := by
    rw [hUw]
    exact wSet_open n H 6
  have hincw := hinc n H hnext
  have hnewlab (α : CandBall d) (hα : α ∈ γ.ancestry) :
      (⟨α.center, α.radius, n + 1⟩ : Label d) ∈ H :=
    Or.inr ⟨γ, hγ, α, hα, rfl⟩
  have hU110 (α : CandBall d) (hα : α ∈ γ.ancestry) :
      eBall α.center (1.10 * α.radius) ⊆ ballsSet Us := by
    intro y hy
    rw [hUw]
    refine hincw.2.1 (mem_iUnion₂.mpr
      ⟨⟨α.center, α.radius, n + 1⟩, ⟨⟨hnewlab α hα, le_rfl⟩, fun h => ?_⟩, hy⟩)
    exact Nat.not_succ_le_self n h.2
  have hV150 (α : CandBall d) (hα : α ∈ γ.ancestry) :
      eBall α.center (1.50 * α.radius) ⊆ ballsSet Vs := by
    intro y hy
    rw [hVw]
    exact hincw.2.2.1 (mem_iUnion₂.mpr
      ⟨⟨α.center, α.radius, n + 1⟩, ⟨hnewlab α hα, le_rfl⟩, hy⟩)
  have hxV : x ∉ ballsSet Vs := by
    rw [hVw, ← hVrem]
    exact hxU
  have hxα (α : CandBall d) (hα : α ∈ γ.ancestry) :
      1.5 * α.radius ≤ vecEuclideanNorm (x - α.center) := by
    refine not_lt.mp fun h => hxV (hV150 α hα ?_)
    change vecEuclideanNorm (x - α.center) < 1.50 * α.radius
    exact h.trans_le (le_of_eq (by norm_num))
  -- the unit-trace solution at `x`
  have hxW : x ∈ repairBall γ := (show vecEuclideanNorm (x - γ.center) < 1.49 * γ.radius
    from hx).trans_le (mul_le_mul_of_nonneg_right (by norm_num) hR.le)
  have hux : |w.u x - 1| ≤ |Cu| * c.profile n γ x := by
    obtain ⟨-, -, hbounds⟩ := hu'
    obtain ⟨-, -, -, huosc⟩ := hbounds w.u w.du hw.1 hw.2.1
    have hxo : x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius) := by
      refine ⟨hxW, fun h => ?_⟩
      obtain ⟨α, hα, hxα'⟩ := mem_iUnion₂.mp h
      change vecEuclideanNorm (x - α.center) < 1.01 * α.radius at hxα'
      linarith only [hxα', hxα α hα, hαpos α hα]
    exact (huosc x hxo).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hP)
  -- the smallest candidate
  obtain ⟨α₀, hα₀, hmin⟩ := hfin.toFinset.exists_min_image (fun α => α.radius)
    ⟨_, hfin.mem_toFinset.mpr hne.choose_spec⟩
  rw [Finite.mem_toFinset] at hα₀
  let τ := p.K.tau p.α
  let ℓm : ℝ := p.S.r n ^ (-(0.2 * τ)) * α₀.radius
  have hℓm : 0 < ℓm := mul_pos (Real.rpow_pos_of_pos hr _) (hαpos α₀ hα₀)
  have hℓmα (α : CandBall d) (hα : α ∈ γ.ancestry) : 1000000 * ℓm ≤ α.radius := by
    have h1 := mul_le_mul_of_nonneg_right hsmallr (hαpos α₀ hα₀).le
    have h2 := hmin α (hfin.mem_toFinset.mpr hα)
    rw [one_mul, mul_assoc] at h1
    exact h1.trans h2
  -- the sweep
  have hpair := hnext
  obtain ⟨hpairU, hcompV⟩ := hcutf
  have hsweep := (hsw'.1 γ hγ).2 w hw
  let J := c.current n γ w
  let dom := SweepDomain.inward (1.8 * γ.radius)
  let VA := activeUnion Us Vs γ.center (1.50 * γ.radius) dom J
  have hinput : SweepInput Us Vs γ.center (1.50 * γ.radius) dom VA J := hsweep.1
  have hspec : SweepSpec κ p kit.sweepQ kit.sweepTheta := hkit.2.2.2.2.2.1
  have hconcl := (((hspec (hstd p.E p.η p.Lam) n).1 Us Vs hpairU γ.center
    (1.50 * γ.radius) dom VA).1) J hinput
  obtain ⟨DQ, DΘ, hQ, _, _, _, _, _, _, hoffQ, hcompW, hnorm, hiii, _⟩ := hconcl
  let J' : Vec d → Vec d := fun y => J y - colDiv DQ y
  let W := sweepSet n Us VA
  have hW : IsOpen W := installProfile_isOpen_sweepSet n Us VA
  have hVA : IsActiveUnion Us Vs γ.center (1.50 * γ.radius) J VA := hinput.2.1
  have hVAV : VA ⊆ ballsSet Vs := fun y hy => (installProfile_sweep_component hVA hy).1
  let B' := eBall γ.center (1.8 * γ.radius)
  have hJ : VecMemLp (2 * d : ℕ) B' J := hinput.1.2.1
  have hJ' : VecMemLp (2 * d : ℕ) B' J' := by
    intro j
    refine (hJ j).sub ?_
    have h : MemLp (fun y => ∑ i, DQ i j y i) (2 * d : ℕ) (volume.restrict B') := by
      refine memLp_finsetSum _ fun i _ => ?_
      exact ((hQ i j).2.2.2.1 i).mono_measure
        (Measure.restrict_mono_set volume (subset_univ B'))
    exact h
  have hJn : MemLp (fun y => vecEuclideanNorm (J y)) (2 * d : ℕ) (volume.restrict B') :=
    GradMemLpOn.memLp_vecEuclideanNorm (show GradMemLpOn B' (2 * d : ℕ) J from hJ)
  have hJn' : MemLp (fun y => vecEuclideanNorm (J' y)) (2 * d : ℕ) (volume.restrict B') :=
    GradMemLpOn.memLp_vecEuclideanNorm (show GradMemLpOn B' (2 * d : ℕ) J' from hJ')
  -- the components of the sweep set
  have hcomp : ∀ C ∈ components W, C ⊆ eBall γ.center (1.51 * γ.radius) ∧
      ((∀ y ∈ C, ∀ y' ∈ C, vecEuclideanNorm (y - y') ≤ ℓm / 100) ∨
        ∃ α ∈ γ.ancestry, C ⊆ eBall α.center (1.51 * α.radius)) := by
    rintro _ ⟨y, hy, rfl⟩
    have hsubA := hcompW y hy
    have hyA : y ∈ VA := connectedComponentIn_nonempty_iff.mp
      ⟨y, hsubA (mem_connectedComponentIn hy)⟩
    obtain ⟨hyV, x₁, hx₁, he⟩ := installProfile_sweep_component hVA hyA
    have h151 : connectedComponentIn (ballsSet Vs) y ⊆ eBall γ.center (1.51 * γ.radius) := by
      rw [he]
      exact hcompV γ hγ x₁ hx₁
    have hCV : connectedComponentIn W y ⊆ connectedComponentIn (ballsSet Vs) y :=
      hsubA.trans (connectedComponentIn_mono y hVAV)
    refine ⟨hCV.trans h151, ?_⟩
    obtain ⟨β, hβsub, hβ⟩ := hdich γ hγ y hyV h151
    rcases hβ with hβ | ⟨α, hα, hcen, hrad⟩
    swap
    · refine Or.inr ⟨α, hα, ?_⟩
      rw [hcen, hrad]
      exact hCV.trans hβsub
    refine Or.inl fun z hz z' hz' => ?_
    have h1 : vecEuclideanNorm (z - β.center) < 1.51 * β.radius := hβsub (hCV hz)
    have h2 : vecEuclideanNorm (z' - β.center) < 1.51 * β.radius := hβsub (hCV hz')
    have h3 := vecEuclideanNorm_add_le (z - β.center) (β.center - z')
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm β.center z'] at h3
    have hβpos : 0 < β.radius := (hst.1.1.1 β hβ).1
    have hC1 : 1 ≤ cRad d := by
      unfold cRad
      have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
      linarith only [hp]
    have h4 : β.radius ≤ p.S.r n ^ (-(0.25 * τ)) * α₀.radius :=
      (le_mul_of_one_le_left hβpos.le hC1).trans ((hαs α₀ hα₀).2.2.2 β hβ)
    have h5 : p.S.r n ^ (-(0.25 * τ)) * α₀.radius =
        p.S.r n ^ (-(0.05 * τ)) * ℓm := by
      simp only [ℓm]
      rw [← mul_assoc, ← Real.rpow_add hr]
      congr 2
      ring
    have h6 : p.S.r n ^ (-(0.05 * τ)) ≤ 1 / 20000 := by
      rw [Real.rpow_neg hr.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h20000
    have h7 : β.radius ≤ 1 / 20000 * ℓm :=
      h4.trans (h5.le.trans (mul_le_mul_of_nonneg_right h6 hℓm.le))
    linarith only [h1, h2, h3, h7, hℓm]
  -- the current off the sweep set
  have hoff : ∀ᵐ y ∂(volume : Measure (Vec d)), y ∈ eBall γ.center (1.50 * γ.radius) →
      y ∉ W → ‖vecEuclideanNorm (J' y)‖ₑ ≤
        (ballsSet Us)ᶜ.indicator (fun z => ‖vecEuclideanNorm (J z)‖ₑ) y := by
    filter_upwards [hoffQ, installProfile_inactive (n := n) hVA hUV] with y h1 h2 hyB hyW
    have e : J' y = J y := by
      simp only [J', h1 hyW, sub_zero]
    rw [e]
    by_cases hyU : y ∈ ballsSet Us
    · rw [h2 hyB hyU hyW, vecEuclideanNorm_eq_zero_iff.mpr rfl, enorm_zero]
      exact zero_le
    · rw [indicator_of_mem (show y ∈ (ballsSet Us)ᶜ from hyU)]
  -- the sweep bounds on one component
  have hCB' : ∀ C ∈ components W, C ⊆ B' := fun C hC =>
    (hcomp C hC).1.trans fun y hy => (show vecEuclideanNorm (y - γ.center) <
      1.51 * γ.radius from hy).trans_le (mul_le_mul_of_nonneg_right (by norm_num) hR.le)
  let Λs : ℝ := 2 ^ (κ.C * ((n : ℝ) + 10) ^ 2)
  have hΛs1 : 1 ≤ Λs := Real.one_le_rpow one_le_two
    (mul_nonneg (zero_le_one.trans κ.one_le_C) (sq_nonneg _))
  have hΛs0 : 0 ≤ Λs := zero_le_one.trans hΛs1
  have hcompq (q : ℕ) (hq0 : q ≠ 0)
      (hq : (q : ℝ≥0∞) ∈ ({2, ((2 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞))
      (hq2 : (q : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞)) :
      ∀ C ∈ components W, ∫⁻ z in C, ‖vecEuclideanNorm (J' z)‖ₑ ^ (q : ℝ) ≤
        ENNReal.ofReal (Λs ^ (q : ℝ)) *
          ∫⁻ z in C \ ballsSet Us, ‖vecEuclideanNorm (J z)‖ₑ ^ (q : ℝ) := by
    intro C hC
    have hCB := hCB' C hC
    obtain ⟨y, hy, rfl⟩ := hC
    have h := hnorm q hq y hy
    exact installProfile_lintegral_of_eLpNorm_le hq0
      (hJn'.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set volume hCB))
      (hJn.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono_set volume (sdiff_subset.trans hCB))) hΛs0 h
  have hc2 := hcompq 2 two_ne_zero (Or.inl (by norm_num))
    (by exact_mod_cast (show 2 ≤ 2 * d by omega))
  have hcd := hcompq (2 * d) (by omega) (Or.inr rfl) le_rfl
  have ecast : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
  rw [ecast] at hcd
  rw [Nat.cast_ofNat] at hc2
  -- the local bounds
  let Λl : ℝ := 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2)
  have hC₁1 : 1 ≤ C₁ := le_max_right _ _
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁1
  have hΛl1 : 1 ≤ Λl := Real.one_le_rpow one_le_two (mul_nonneg hC₁0 (sq_nonneg _))
  have hΛl0 : 0 ≤ Λl := zero_le_one.trans hΛl1
  have hlocal (y : Vec d) (ℓ : ℝ) (h1 : ℓm ≤ ℓ)
      (h2 : ∀ β ∈ γ.ancestry, 16 * ℓ ≤ vecEuclideanNorm (y - β.center) - 1.05 * β.radius)
      (h3 : eBall y (8 * ℓ) ⊆ eBall γ.center (1.8 * γ.radius)) :
      (∫⁻ z in eBall y (2 * ℓ) \ ballsSet Us, ‖vecEuclideanNorm (J z)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((C₁ * c.profile n γ y / ℓ) ^ (2 : ℝ)) *
          volume (eBall y (2 * ℓ))) ∧
      ∫⁻ z in eBall y ℓ \ ballsSet Us, ‖vecEuclideanNorm (J z)‖ₑ ^ (2 * (d : ℝ)) ≤
        ENNReal.ofReal ((C₁ * Λl * c.profile n γ y / ℓ) ^ (2 * (d : ℝ))) *
          volume (eBall y ℓ) := by
    have hℓ : 0 < ℓ := hℓm.trans_le h1
    have hPy : 0 ≤ c.profile n γ y :=
      installProfile_profile_nonneg c n hcfin hfin (show 0 ≤ c.p.K.cShell by
        change 0 ≤ p.K.cShell
        linarith only [hcS2]) hcor (fun α hα => (hαpos α hα).le) y
    have hb := hlocI y ℓ ⟨α₀, hα₀, h1⟩ h2 h3
    -- one exponent at a time
    have key (q : ℕ) (hq : q ≠ 0) (S : Set (Vec d)) (hSm : MeasurableSet S) (hS : S ⊆ B')
        (hS0 : volume S ≠ 0)
        (hSt : volume S ≠ ⊤) (i : Fin 8) (hi : wSet n H i ⊆ ballsSet Us) (A : ℝ)
        (hA : 0 ≤ A)
        (h : ENNReal.ofReal ℓ * vecAvgLpNorm q S
          (vecIndicator (dilatedSet p n H i)ᶜ J) ≤ ENNReal.ofReal A) :
        ∫⁻ z in S \ ballsSet Us, ‖vecEuclideanNorm (J z)‖ₑ ^ (q : ℝ) ≤
          ENNReal.ofReal ((A / ℓ) ^ (q : ℝ)) * volume S := by
      have hmeas : MeasurableSet (dilatedSet p n H i) := by
        rw [dilatedSet_eq_wSet]
        exact (wSet_open n H i).measurableSet
      have hm : AEStronglyMeasurable
          (fun z => vecEuclideanNorm (vecIndicator (dilatedSet p n H i)ᶜ J z))
          (volume.restrict S) := by
        have e : (fun z => vecEuclideanNorm (vecIndicator (dilatedSet p n H i)ᶜ J z)) =
            (dilatedSet p n H i)ᶜ.indicator (fun z => vecEuclideanNorm (J z)) := by
          funext z
          by_cases hz : z ∈ (dilatedSet p n H i)ᶜ
          · simp only [vecIndicator, hz, ite_true, indicator_of_mem]
          · simp only [vecIndicator, hz, ite_false, indicator_of_notMem, not_false_eq_true]
            exact vecEuclideanNorm_eq_zero_iff.mpr rfl
        rw [e]
        exact (hJn.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono_set volume hS)).indicator hmeas.compl
      have h' := installProfile_lintegral_of_avg hq hm hS0 hSt hℓ hA h
      refine le_trans ?_ h'
      refine le_trans (le_of_eq ?_) (lintegral_mono_set (sdiff_subset : S \ ballsSet Us ⊆ S))
      refine setLIntegral_congr_fun (hSm.diff hUo.measurableSet) fun z hz => ?_
      have hzi : z ∈ (dilatedSet p n H i)ᶜ := by
        rw [dilatedSet_eq_wSet]
        exact fun h => hz.2 (hi h)
      simp only [vecIndicator, hzi, ite_true]
    have hW4 : wSet n H 4 ⊆ ballsSet Us := by
      rw [hUw]
      exact h45.trans h56
    have hW5 : wSet n H 5 ⊆ ballsSet Us := by
      rw [hUw]
      exact h56
    have hS2 : eBall y (2 * ℓ) ⊆ B' := fun z hz => h3
      ((show vecEuclideanNorm (z - y) < 2 * ℓ from hz).trans_le (by linarith only [hℓ]))
    have hS1 : eBall y ℓ ⊆ B' := fun z hz => h3
      ((show vecEuclideanNorm (z - y) < ℓ from hz).trans_le (by linarith only [hℓ]))
    have h2ℓ : 0 < 2 * ℓ := by positivity
    have hC01 : C₀ ≤ C₁ := le_max_left _ _
    constructor
    · have h := key 2 two_ne_zero _ (installProfile_measurableSet_eBall y _) hS2
        (installProfile_volume_eBall_pos y h2ℓ).ne'
        (installProfile_volume_eBall_ne_top y h2ℓ) 4 hW4 (C₁ * c.profile n γ y)
        (mul_nonneg hC₁0 hPy) (by
          rw [Nat.cast_ofNat]
          exact hb.1.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hC01 hPy)))
      rwa [Nat.cast_ofNat] at h
    · have h := key (2 * d) (by omega) _ (installProfile_measurableSet_eBall y _) hS1
        (installProfile_volume_eBall_pos y hℓ).ne'
        (installProfile_volume_eBall_ne_top y hℓ) 5 hW5 (C₁ * Λl * c.profile n γ y)
        (mul_nonneg (mul_nonneg hC₁0 hΛl0) hPy) (by
          refine hb.2.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right ?_ hPy))
          exact mul_le_mul hC01 (Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_right hC01 (sq_nonneg _)))
            (Real.rpow_nonneg zero_le_two _) hC₁0)
      rwa [ecast] at h
  -- the splitting
  have hmain := hsplitI c n γ hfin hne hcfin (show 0 ≤ c.p.K.cShell by
      change 0 ≤ p.K.cShell
      linarith only [hcS2]) hcor hαpos hcosn hαR hiso x hx hxα ℓm hℓm hℓmα (ballsSet Us) W hUo
    hW hU110 J J' hJn.aestronglyMeasurable.enorm hJn'.aestronglyMeasurable.enorm hoff C₁
    (C₁ * Λl) Λs hC₁0 (mul_nonneg hC₁0 hΛl0) hΛs0
    (fun y ℓ h1 h2 h3 => (hlocal y ℓ h1 h2 h3).1)
    (fun y ℓ h1 h2 h3 => (hlocal y ℓ h1 h2 h3).2) hc2 hcd hcomp
  -- the primitive at `x`
  let L : ℝ := Real.log (8 * γ.radius / (1000 * ℓm)) + 1 + γ.ancestry.ncard
  have hL : L ≤ max CL 0 * Real.log (p.S.r n) :=
    (hcnt α₀ hα₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (zero_le_one.trans hlog))
  have hL0 : 0 ≤ L := by
    have h1 : 1000 * ℓm ≤ 8 * γ.radius := by
      have h2 := (hαR α₀ hα₀).1
      linarith only [h2, hℓmα α₀ hα₀, hℓm, hαpos α₀ hα₀]
    have h2 : 0 ≤ Real.log (8 * γ.radius / (1000 * ℓm)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr h1)
    have h3 : (0 : ℝ) ≤ γ.ancestry.ncard := Nat.cast_nonneg _
    simp only [L]
    linarith only [h2, h3]
  let T : ℝ := Ks * (1 + Λs) * (C₁ + C₁ * Λl) * L * c.profile n γ x
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKs
    (by linarith only [hΛs0])) (add_nonneg hC₁0 (mul_nonneg hC₁0 hΛl0))) hL0) hP
  have hint : ∫ y in eBall γ.center (1.50 * γ.radius),
      vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) * vecEuclideanNorm (J y - colDiv DQ y) ≤
      T := by
    refine installProfile_integral_le (fun y => mul_nonneg
      (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _) (vecEuclideanNorm_nonneg _)) hT ?_
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) hmain
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _),
      Real.enorm_of_nonneg (vecEuclideanNorm_nonneg _)]
  have hxB : x ∈ eBall γ.center (1.50 * γ.radius) \ VA :=
    ⟨(show vecEuclideanNorm (x - γ.center) < 1.49 * γ.radius from hx).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) hR.le), fun h => hxV (hVAV h)⟩
  have hΘ : matNorm (c.pGroup kit n γ w x) ≤ κ.C * T :=
    (hiii x hxB).trans (mul_le_mul_of_nonneg_left hint (zero_le_one.trans κ.one_le_C))
  -- the arithmetic of the constants
  have hlog0 : 0 ≤ Real.log (p.S.r n) := zero_le_one.trans hlog
  have hCL0 : 0 ≤ max CL 0 := le_max_right _ _
  let Y : ℝ := Λs * Λl * Real.log (p.S.r n) * c.profile n γ x
  have hY : 0 ≤ Y := mul_nonneg (mul_nonneg (mul_nonneg hΛs0 hΛl0) hlog0) hP
  have hTY : T ≤ 4 * Ks * C₁ * max CL 0 * Y := by
    have h1 : 1 + Λs ≤ 2 * Λs := by linarith only [hΛs1]
    have h2 : C₁ + C₁ * Λl ≤ 2 * (C₁ * Λl) := by
      have h := le_mul_of_one_le_right hC₁0 hΛl1
      linarith only [h]
    have h3 : Ks * (1 + Λs) * (C₁ + C₁ * Λl) * L ≤
        Ks * (2 * Λs) * (2 * (C₁ * Λl)) * (max CL 0 * Real.log (p.S.r n)) := by
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hKs) h2
        (add_nonneg hC₁0 (mul_nonneg hC₁0 hΛl0))
        (mul_nonneg hKs (mul_nonneg zero_le_two hΛs0))) hL hL0 ?_
      exact mul_nonneg (mul_nonneg hKs (mul_nonneg zero_le_two hΛs0))
        (mul_nonneg zero_le_two (mul_nonneg hC₁0 hΛl0))
    refine (mul_le_mul_of_nonneg_right h3 hP).trans_eq ?_
    simp only [Y]
    ring
  have hu1 : |w.u x - 1| ≤ |Cu| * Y := by
    refine hux.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    have h1 : 1 ≤ Λs * Λl * Real.log (p.S.r n) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hΛs1 hΛl1) hlog
    exact le_mul_of_one_le_left hP h1
  have hsum : |w.u x - 1| + matNorm (c.pGroup kit n γ w x) ≤ (A + |Cu|) * Y := by
    have h := mul_le_mul_of_nonneg_left hTY (zero_le_one.trans κ.one_le_C)
    have e : κ.C * (4 * Ks * C₁ * max CL 0 * Y) = A * Y := by
      simp only [A]
      ring
    rw [add_mul]
    linarith only [hu1, hΘ, h, e]
  let C : ℝ := max (A + |Cu|) (κ.C + C₁)
  have hCY : Λs * Λl ≤ 2 ^ (C * ((n : ℝ) + 10) ^ 2) := by
    simp only [Λs, Λl]
    rw [← Real.rpow_add two_pos, ← add_mul]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hC0 : 0 ≤ C := le_trans (add_nonneg (zero_le_one.trans κ.one_le_C) hC₁0)
    (le_max_right _ _)
  refine hsum.trans ?_
  change (A + |Cu|) * Y ≤ C * 2 ^ (C * ((n : ℝ) + 10) ^ 2) * Real.log (p.S.r n) *
    c.profile n γ x
  have h1 : (A + |Cu|) * Y ≤ C * Y := mul_le_mul_of_nonneg_right (le_max_left _ _) hY
  refine h1.trans ?_
  have h2 : Y ≤ 2 ^ (C * ((n : ℝ) + 10) ^ 2) * Real.log (p.S.r n) * c.profile n γ x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCY hlog0) hP
  refine (mul_le_mul_of_nonneg_left h2 hC0).trans_eq ?_
  ring

end IsotropicDrift.Construction

end
