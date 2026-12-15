/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.InductionStep.CutoffSupport
import IsotropicDrift.Proofs.InductionStep.H3Early
import IsotropicDrift.Proofs.InductionStep.InstallFactorsRegular
import IsotropicDrift.Proofs.Probability.GoodEvent

/-!
# (H3), positivity and skew symmetry, of the induction step (Section 5)

Through stage `8` the pair `(ρ_{n+1}, h_{n+1})` is the update. Later
`ρ_{n+1} = g_all ρ'_{n+1}` and `h_{n+1} = g_all h'_{n+1} + h^add_all` a.e., and both sides of the
first identity are continuous, so `ρ_{n+1} > 0` everywhere because `u_γ > 0` (`l.unit`) and
`0 ≤ ζ_γ ≤ 1`. For the second identity, `h'_{n+1}` is skew (`p.update`(a)) and so is each
`h^add_γ = ζ_γ 𝐏_γ`, by the sweep clause of the kit applied to the current of the installation
(`d.install`, Section 13); the state is continuous, so `h_{n+1}` is skew everywhere. The paper
does not mention the skew symmetry of `h_{n+1}` at Section 5.

The inputs are the statements `update_a`, `records_and_sealing`,
`unit_trace_solution` and
`installation_sweep_input`, repeated verbatim.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (H3), positivity and skew symmetry, at stage `n + 1` (Section 5). The inputs are
the statements `update_a`, `records_and_sealing`, `unit_trace_solution` and
`installation_sweep_input`. -/
theorem h3_pos_skew_succ_of_inputs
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
    (h_records_and_sealing :
      ForConstructionsK fun p kit _ _ P X =>
        ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
          (∀ i ≤ n, InductionHypothesis  p kit P X run i) →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
            -- (i)
            (pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ⊆ c.mask (n + 1) ∧
              ∀ e ∈ (run.state (n + 1) ω).pending,
                ∀ x ∈ region (c.holes (n + 1)) (eBall e.baseCenter e.baseRadius),
                  ∀ ε : ℝ, 0 < ε → ∃ y ∈ c.cluster e.owner,
                    PDE.vecEuclideanNorm (x - y) < p.S.r (n + 1) + ε) ∧
            -- (ii)
            (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω → ∀ h : ℕ, h ≤ n → n + 1 ≤ h + 9 →
              ∀ S : Set (PDE.Vec d), c.IsRawSites h S →
                (c.clusterSet h S ∩ cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty →
                ∀ y ∈ c.clusterSet h S, ∀ y' ∈ c.clusterSet h S,
                  PDE.vecEuclideanNorm (y - y') ≤ c.aRad h) ∧
            -- (iii)
            (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω →
              SealAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
              ResidualBoundAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
              c.mask n ∩ cube (latticePoint z) (32 * p.S.r (n + 1)) ⊆
                pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ∪ c.newRegion n) ∧
            -- (iv)
            (IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
              LabelCountFive p.S (run.state (n + 1) ω).labels ∧
              ∀ γ ∈ c.admitted n, γ.radius ≤ p.S.r (n + 1) ∧
                ∀ q ∈ groupRecords γ, c.cluster q ⊆ closedEBall γ.center γ.radius))
    (h_unit_trace_solution :
      ∃ cS : ℝ, 2 ≤ cS ∧ ∃ C : ℝ,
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
    (h_installation_sweep_input :
      ForConstructionsK fun p kit _ _ P X =>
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
    (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω, InRealizationSpace p.Lam ω →
        (∀ x, 0 < (run.state (n + 1) ω).fields.rho x) ∧
        (∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
          -(run.state (n + 1) ω).fields.h x) := by
  obtain ⟨cS, -, _, h_unit⟩ := h_unit_trace_solution
  have h := (((h3_pos_skew_early_succ_of_inputs h_update_a).and h_update_a).and
    (h_records_and_sealing.and h_unit)).and ((h_installation_sweep_input.and
      (forConstructionsK_cShell_ge (d := d) cS)).and
    ((forConstructionsK_of_forParameters forParameters_zeta_eq_zero_of_far).and
      (forConstructionsK_standing hd)))
  refine h.mono ?_
  intro p kit Ω _ P X h run n hrun hI ω hω
  obtain ⟨⟨⟨hearly, hua⟩, hrec, hunit⟩, ⟨hsweep, hcS⟩, hfar, κ, hkit, hstand⟩ := h
  by_cases hn : n < 8
  · exact hearly run n hn hrun hI ω hω
  have hn8 : 8 ≤ n := Nat.le_of_not_lt hn
  have hIn := hI n le_rfl
  have hrunn := hrun.restrict (Nat.le_succ n)
  have hupd : ∀ ω, InRealizationSpace p.Lam ω →
      updateStepRel p kit (good p kit run) run n ω :=
    fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1
  obtain ⟨-, hlab, -, hrep, w, hw, hrho, hh⟩ := hrun.step n (Nat.lt_succ_self n) ω hω
  let c : RepairCtx d := RepairCtx.ofRun p (good p kit run) run ω
  have hadm := (hrec run n hrun hI ω hω c rfl).2.2.2.1
  have hskew' : ∀ x, IsSkew ((run.upd n ω).h x) :=
    ((hua run n hrunn hI hupd).2.2.2 ω hω).2.2.1
  have hχ := ((hua run n hrunn hI hupd).2.2.2 ω hω).2.2.2.1
  have hupr := hrun.upd_representative n (Nat.lt_succ_self n) ω
  have hzero : ∀ γ ∈ c.admitted n, ∀ x,
      1.49 * γ.radius < PDE.vecEuclideanNorm (x - γ.center) → c.zeta n γ x = 0 :=
    hfar c rfl n hn8 (hIn.h2 ω hω).1
  have hupos : ∀ γ ∈ c.admitted n, ∀ x ∈ repairBall γ, 0 < (w γ).u x := by
    intro γ hγ
    exact ((hunit hcS run n hn8 hrunn hI hupd ω hω c rfl γ hγ).2.2 (w γ).u (w γ).du
      (hw γ hγ).1 (hw γ hγ).2.1).2.1
  have hg := c.continuous_pos_gAll n (by omega) w hzero (fun γ hγ => (hw γ hγ).2.1) hupos
  have hρ : (run.state (n + 1) ω).fields.rho =
      fun x => c.gAll n w x * (run.upd n ω).rho x :=
    (hrep.1.ae_eq_iff_eq (μ := volume) (hg.1.mul hupr.1)).mp hrho
  refine ⟨fun x => ?_, ?_⟩
  · rw [hρ]
    refine mul_pos (hg.2 x) ?_
    exact (div_pos_iff_of_pos_right (hIn.h3 ω hω |>.2.2.1 x)).mp (hχ x)
  -- skew symmetry
  have hpair : IsIncreasingPairBalls p n
      (dilatedBalls p n (c.nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls p n (c.nextLabels n) ⟨7, by decide⟩) := by
    refine ⟨hn8, c.nextLabels n, ?_, ⟨7, by decide⟩, by decide, ⟨6, by decide⟩, rfl, rfl, rfl⟩
    have : (run.state (n + 1) ω).labels = c.nextLabels n := hlab
    exact this ▸ hadm
  have hinput := (hsweep run n hn8 hrunn hI hupd ω hω).1
  have hadd : ∀ γ ∈ c.admitted n, ∀ x, IsSkew (c.haddGroup kit n γ (w γ) x) := by
    intro γ hγ x
    have hS := ((hinput γ hγ).2 (w γ) (hw γ hγ)).1
    have hconcl := ((hkit.2.2.2.2.2.1 hstand n).1 _ _ hpair γ.center (1.50 * γ.radius)
      (SweepDomain.inward (1.8 * γ.radius)) _).1 (c.current n γ (w γ)) hS
    obtain ⟨-, -, -, -, -, hΘ, -⟩ := hconcl
    exact c.isSkew_haddGroup n kit γ (w γ) hΘ x
  have hsum : ∀ x, IsSkew (c.gAll n w x • (run.upd n ω).h x + c.hAddAll kit n w x) :=
    fun x => by
      have h1 : ((run.upd n ω).h x).transpose = -(run.upd n ω).h x := hskew' x
      have h2 : (c.hAddAll kit n w x).transpose = -c.hAddAll kit n w x :=
        c.isSkew_hAddAll n kit w (fun γ hγ => hadd γ hγ x)
      change (c.gAll n w x • (run.upd n ω).h x + c.hAddAll kit n w x).transpose =
        -(c.gAll n w x • (run.upd n ω).h x + c.hAddAll kit n w x)
      rw [Matrix.transpose_add, Matrix.transpose_smul, h1, h2, smul_neg, neg_add]
  have hae : (fun x => ((run.state (n + 1) ω).fields.h x).transpose) =ᵐ[volume]
      fun x => -(run.state (n + 1) ω).fields.h x := by
    filter_upwards [hh] with x hx
    have : IsSkew ((run.state (n + 1) ω).fields.h x) := by
      rw [hx]
      exact hsum x
    exact this
  have heq := (hrep.2.1.matrix_transpose.ae_eq_iff_eq (μ := volume) hrep.2.1.neg).mp hae
  exact fun x => congrFun heq x

end IsotropicDrift.Construction

end
