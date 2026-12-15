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
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.InstallProfile.Geometry
import IsotropicDrift.Proofs.InstallProfile.Instance
import IsotropicDrift.Proofs.InstallProfile.Points
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.UnitA.Cutoff
import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Foundations.UnitCore.QuotientRamp

/-!
# The local current bounds `e.rep.local`

The claim of Section 13, in the proof of Proposition `p.install`: with
`ℓ_min = r^{-.2τ} r̃_min` and `𝔡(z) = min_{α∈γ} (|z - x_α| - 1.05 r̃_α)`, if
`ℓ_min ≤ ℓ ≤ 𝔡(z)/16` and `B_{8ℓ}(z) ⊆ B_{1.8 R}(x_γ)`, then
`ℓ ‖1_{ℝ^d∖𝒲_4} J‖_{L̲²(B_{2ℓ}(z))} ≤ C 𝒫_γ(z)` and
`ℓ ‖1_{ℝ^d∖𝒲_5} J‖_{L̲^{2d}(B_ℓ(z))} ≤ C Λ 𝒫_γ(z)`, `Λ = 2^{C(n+10)²}`.

The constant `C` is chosen after the fixed kit data and before the dimensional constants. The
removed sets `𝒲_4 ⊆ 𝒲_5` are those of `p.enlargement` on `ℋ_t = c.nextLabels n`; by
`installProfile_dilatedSet_next` they coincide with the sets built on `ℋ_n`.

The hypotheses `h_unit`, `h_sweep`, `h_cutoffs` and `h_update_a` are the statements of
`unit_trace_solution`, `installation_sweep_input`, `repair_cutoffs_sweep` and `update_a`. Only the first and the last are used here.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

/-- A statement with a constant chosen in advance holds under the prefix with a constant. -/
private theorem installProfile_forConstructionsKC
    {Ψ : ℝ → ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      Measure Ω → (Ω → Realization d) → Prop} (C : ℝ) (h : ForConstructionsK (Ψ C)) :
    ForConstructionsKC Ψ :=
  fun κ => ⟨C, h κ⟩

/-- The dimensional constants may be taken as small, respectively large, as needed. -/
theorem installProfile_dim_facts (cS : ℝ) :
    ForHierarchyScales d fun K _ _ => K.cEff ≤ 1 / 8 ∧ K.c0 ≤ 1 / 16 ∧ cS ≤ K.cShell := by
  unfold ForHierarchyScales EventuallyDim EventuallyScales
  refine Eventually.of_forall fun _ => ?_
  have hEff : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ 1 / 8 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))
  refine hEff.mono fun cEff hcEff => ?_
  refine Eventually.of_forall fun _ => ?_
  refine (eventually_ge_atTop cS).mono fun cShell hShell => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  have h0 : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ 1 / 16 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))
  refine h0.mono fun c0 hc0 K _ hE _ hS h0' E _ _ _ α _ _ => ?_
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ =>
    ⟨by rwa [hE], by rwa [h0'], by rwa [hS]⟩

/-- The deterministic facts about the construction used for the local current bounds. -/
theorem installProfile_all_facts :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      (3 ≤ d ∧
        (4 : ℝ) ≤ p.S.r n ^ (0.20 * p.K.tau p.α) ∧
        (20000 : ℝ) ≤ p.S.r n ^ (0.05 * p.K.tau p.α) ∧
        (2 * p.K.cShell) ^ p.capW0 n ≤ p.S.r n ^ (0.0005 * p.K.tau p.α)) ∧
      (IsIncreasingPairBalls p n (dilatedBalls p n (c.nextLabels n) 4)
          (dilatedBalls p n (c.nextLabels n) 5) ∧
        dilatedSet p n (c.nextLabels n) 4 = dilatedSet p n (c.st n).labels 4 ∧
        dilatedSet p n (c.nextLabels n) 4 ⊆ dilatedSet p n (c.nextLabels n) 5 ∧
        dilatedSet p n (c.nextLabels n) 4 ⊆ oldObstacle p (c.st n).labels ∧
        dilatedSet p n (c.nextLabels n) 4 ⊆
          ⋃ β ∈ (c.st n).labels, eBall β.center (2.10 * β.radius)) ∧
      ∀ γ ∈ c.admitted n,
        (0 < γ.radius ∧ Continuous (c.theta n γ) ∧ (∀ x, |c.theta n γ x| ≤ 1)) ∧
        γ.ancestry.Finite ∧ (groupCores γ).Finite ∧
        (groupCores γ).ncard ≤ p.capW0 n ∧
        (∀ α ∈ γ.ancestry, 0 < α.radius ∧
          cRad d * α.radius ≤
            p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1) / 400 ∧
          tsupport (c.phi n α) ⊆ closedEBall α.center (3.96 * (cRad d * α.radius)) ∧
          ∀ β ∈ (c.st n).labels,
            cRad d * β.radius ≤ p.S.r n ^ (-(0.25 * p.K.tau p.α)) * α.radius) ∧
        ∀ co ∈ groupCores γ, ∃ α ∈ γ.ancestry, 0 ≤ co.radius ∧
          closedEBall co.center co.radius ⊆ closedEBall α.center α.radius ∧
          eBall co.center (p.S.r n ^ (0.20 * p.K.tau p.α) * co.radius) ⊆
            closedEBall α.center α.radius := by
  refine forParameters_imp₂
    (forParameters_imp₂ installProfile_scale_facts installProfile_obstacle_facts
      (fun p h₁ h₂ => show _ from And.intro h₁ h₂))
    (forParameters_imp₂ installProfile_group_facts unit_group_cutoff
      (fun p h₁ h₂ => show _ from And.intro h₁ h₂)) ?_
  intro p ⟨hs, ho⟩ ⟨hg, hcut⟩ c hc n hn hH h5
  refine ⟨⟨hs.1, hs.2 n hn⟩, ho c hc n hn hH h5, fun γ hγ => ?_⟩
  obtain ⟨_, h₁, h₂, h₃, h₄, h₅⟩ := hg c hc n hn hH h5 γ hγ
  obtain ⟨hR, hθc, hθ1, _⟩ := hcut c hc n hn hH h5 γ hγ
  exact ⟨⟨hR, hθc, hθ1⟩, h₁, h₂, h₃, h₄, h₅⟩

/-- **The local current bounds `e.rep.local`** (Section 13). The point `z`
and the radius `ℓ` satisfy `ℓ_min ≤ ℓ` (some candidate of `γ` has `r^{-.2τ} r̃_α ≤ ℓ`),
`ℓ ≤ 𝔡(z)/16` and `B_{8ℓ}(z) ⊆ B_{1.8 R_rep}(x_γ)`; `J = c.current n γ w` for a witness `w`
of the unit-trace problem. -/
theorem rep_local_bounds_of_inputs (hd : 3 ≤ d)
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
    (_h_sweep :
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
    (_h_cutoffs :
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
        ∀ (z : PDE.Vec d) (ℓ : ℝ),
          (∃ α ∈ γ.ancestry, p.S.r n ^ (-(0.2 * p.K.tau p.α)) * α.radius ≤ ℓ) →
          (∀ α ∈ γ.ancestry,
            16 * ℓ ≤ PDE.vecEuclideanNorm (z - α.center) - 1.05 * α.radius) →
          eBall z (8 * ℓ) ⊆ eBall γ.center (1.8 * γ.radius) →
          ENNReal.ofReal ℓ * vecAvgLpNorm 2 (eBall z (2 * ℓ))
              (vecIndicator (dilatedSet p n (c.nextLabels n) 4)ᶜ (c.current n γ w)) ≤
            ENNReal.ofReal (C * c.profile n γ z) ∧
          ENNReal.ofReal ℓ * vecAvgLpNorm (2 * d : ℕ) (eBall z ℓ)
              (vecIndicator (dilatedSet p n (c.nextLabels n) 5)ᶜ (c.current n γ w)) ≤
            ENNReal.ofReal (C * 2 ^ (C * ((n : ℝ) + 10) ^ 2) * c.profile n γ z) := by
  obtain ⟨cS, hcS, Cu, hunit⟩ := h_unit
  have hd2 : (0 : ℝ) ≤ 2 ^ (d - 2) := by positivity
  obtain ⟨C0, κg, hC0, hinst⟩ := installProfile_instance hd (|Cu| * 2 ^ (d - 2))
    (mul_nonneg (abs_nonneg _) hd2)
  let C : ℝ := max C0 κg.C
  have hCC0 : C0 ≤ C := le_max_left _ _
  have hCκ : κg.C ≤ C := le_max_right _ _
  have hK := (hunit.and h_update_a).and
    (forConstructionsK_of_forParameters (installProfile_all_facts (d := d)))
  have hscales := ForHierarchyScales.and
    (ForHierarchyScales.and (harnack_kit_standing hd κg)
      (UnitCore.exists_conductor_quotient_ramp (d := d) hd))
    (installProfile_dim_facts (d := d) cS)
  refine installProfile_forConstructionsKC C (ForConstructionsK.of_env hK _ hscales ?_)
  intro κ p kit Ω _ P _ a bs _ _ _ hηc hL1 hL2 _ _ _ _ _ _ hΦ hΨ run n hn hrun hI hupd
    ω hω c hc γ hγ w hw z ℓ hmin hdist hball
  obtain ⟨⟨hstd, hrampS⟩, hcEff, hc0, hcShell⟩ := hΦ
  obtain ⟨⟨hu, hua⟩, hfacts⟩ := hΨ
  have hIn := hI n le_rfl
  have hu' := hu hcShell run n hn hrun hI hupd ω hω c hc γ hγ
  subst hc
  set c : RepairCtx d := RepairCtx.ofRun p (good p kit run) run ω with hcdef
  have hcp : c.p = p := rfl
  have hst : IsAdmissibleHierarchy p.S n (c.st n).labels ∧
      LabelCountFive p.S (c.st n).labels := hIn.h2 ω hω
  obtain ⟨⟨_, h4r, h20000, hcap⟩, ⟨hpair, hnext4, h45, h4K, h4B⟩, hgroups⟩ :=
    hfacts c hcp n hn hst.1 hst.2
  obtain ⟨⟨hR, hθc, hθ1⟩, hfin, hcfin, hncard, hαs, hcos⟩ := hgroups γ hγ
  obtain ⟨-, -, hskew, hχ, -, -, hnearI⟩ := (hua run n hrun hI hupd).2.2.2 ω hω
  have hρpos (x : Vec d) : 0 < (c.upd n).rho x := by
    have hρn : 0 < (run.state n ω).fields.rho x := (hIn.h3 ω hω).2.2.1 x
    have h := mul_pos (hχ x) hρn
    rwa [div_mul_cancel₀ _ hρn.ne'] at h
  have hrep : (c.upd n).IsRepresentative := (hupd ω hω).1
  have hr : 0 < p.S.r n := by
    unfold ScaleParameters.r
    positivity
  obtain ⟨α₀, hα₀, hℓmin⟩ := hmin
  have hℓ : 0 < ℓ :=
    (mul_pos (Real.rpow_pos_of_pos hr _) (hαs α₀ hα₀).1).trans_le hℓmin
  have hcShell2 : 2 ≤ p.K.cShell := hcS.trans hcShell
  -- the unit-trace solution near `z`
  obtain ⟨-, -, hbounds⟩ := hu'
  obtain ⟨-, hupos, huH, huosc⟩ := hbounds w.u w.du hw.1 hw.2.1
  obtain ⟨hUW, hext, hPz, hosc, habsu⟩ := installProfile_points c n hR hfin hcfin hcShell2 h4r
    (fun α hα => (hαs α hα).1) hcos hℓ hdist hball (u := w.u) (Cu := Cu) hupos
    (fun x hx => (huH x hx).2) (fun x hx => (huosc x hx).1)
  -- the ramp
  obtain ⟨ξ, hlip, hrange, hξs, hξ1, hξg, hξ0⟩ := installProfile_ramp c n
    (fun β hβ => (hst.1.1.1 β hβ).1) (hαs α₀ hα₀).1 h20000
    (fun β hβ => (hαs α₀ hα₀).2.2.2 β hβ) hℓmin hr
    (hrampS n (c.st n).labels hst.1 z (2 * ℓ) (mul_pos two_pos hℓ))
  -- the realization
  have hΛ : p.Lam ≤ 1 + p.K.c0 := hL2.trans (add_le_add_right hηc.le 1)
  have haclose : ∀ᵐ y ∂(volume : Measure (Vec d)), OpNormLe (c.ω.a y - 1) (1 / 4) := by
    filter_upwards [hω.ae_isEllipticMatrix hL1] with y hy
    exact opNormLe_sub_one_of_isEllipticMatrix hy hΛ (hc0.trans (by norm_num))
      (by norm_num) (hc0.trans (by norm_num))
  have hacoer : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
      vecNormSq ξ ≤ vecDot ξ (matVecMul (c.ω.a y) ξ) :=
    hω.2.1.mono fun _ hy ξ => (hy ξ).1
  have hmain := hinst c (hstd p.E p.η p.Lam) hcEff hcShell2 n hn hpair hnext4 h45 h4K γ hγ hR
    hθc hθ1 hfin hcfin hncard hcap (fun α hα => ⟨(hαs α hα).1, (hαs α hα).2.1⟩)
    (fun α hα => (hαs α hα).2.2.1)
    (fun co hco => by
      obtain ⟨_, _, h, _⟩ := hcos co hco
      exact h)
    hω.1 hacoer haclose (hω.2.2 _) hrep hρpos hskew hnearI w hw.1 z ℓ hℓ hdist hUW hext hPz
    hosc habsu ξ hlip hrange hξs hξ1 hξg (hξ0.mono fun x hx h => hx (h4B h))
  refine ⟨hmain.1.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hCC0 hPz)), hmain.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine mul_le_mul_of_nonneg_right ?_ hPz
  refine mul_le_mul hCC0 (Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_right hCκ (sq_nonneg _))) (Real.rpow_nonneg zero_le_two _) ?_
  exact (zero_le_one.trans hC0).trans hCC0

end IsotropicDrift.Construction

end
