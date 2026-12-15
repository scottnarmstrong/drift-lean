/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Proofs.MomentsClose.StageFacts
public import IsotropicDrift.Proofs.MomentsClose.LastHitAlong
import IsotropicDrift.Proofs.MomentsClose.CoreRadius
import IsotropicDrift.Proofs.MomentsClose.CoreHitAt
import IsotropicDrift.Proofs.MomentsClose.ScalePrefix
import IsotropicDrift.Proofs.MomentsClose.SupMeasurable
import IsotropicDrift.Proofs.Moments1.UnitFactor
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.Density.Context
import IsotropicDrift.Proofs.Probability.GoodEvent

/-! # Step 1 of the proof of `p.moments` from the statements (Section 14)

`last_hit_density_moment_of_drafts` is the statement `moments` with (e.mom.chain) (Steps 2–9) as an
explicit hypothesis, proved from the statements `update_a`, `unit_trace_solution` and `contact`, repeated
verbatim, under the construction prefix. The closing inputs of `last_hit_density_moment` are:

* `hrel`: `ρ_j = χ_j g_all ρ_{j-1}` at every point, from `stage_facts_of_drafts` (`g_all` is continuous
  and positive, so the almost everywhere identity of `InstallRel` holds everywhere);
* `hcorepos`: `admitted_core_radius_pos`;
* `hvol` for `χ`: `vext_volume_pos`, inside `stage_facts_of_drafts`;
* the measurability of `M_j`: `aemeasurable_supOsc_of_local` from (Loc); of `E_j`, `𝒲_j`, `N_j^core`:
  the statement `contact`;
* `hlsum`: `sum_Ioc_chiLogBound_le`; `h120`, `hR1`: `forConstructionsK_moment_scales`.

On the null set of realizations outside the realization space the factors are `χ = g = 1`. The
inclusion `E_j ⊆ 𝒲_j` and (e.mom.chain) are required almost surely only.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Step 1 of the proof of `p.moments` (Section 14), under the statements `update_a`,
`unit_trace_solution` and `contact`. The hypotheses before `∀ z` are those of the statement `moments`;
`hchain` is (e.mom.chain) (Section 14), almost surely, the output of Steps 2–9. -/
theorem last_hit_density_moment_of_drafts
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
    (h_contact :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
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
    (hd : 3 ≤ d) :
    ForConstructionsK fun p kit Ω _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      -- (H1)
      (IsLocalState p.Lam (p.S.m (n + 1)) (12 * p.S.r (n + 1)) (run.state (n + 1)) ∧
        IsShiftCovariantState (run.state (n + 1)) ∧
        IsPermCovariantState (run.state (n + 1))) →
      (IsLocalEvents p.Lam (p.S.m (n + 1)) (30 * p.S.r (n + 1)) (good p kit run (n + 1)) ∧
        IsCovariantEvents (good p kit run (n + 1))) →
      -- (H2)
      (∀ ω, InRealizationSpace p.Lam ω →
        IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
          LabelCountFive p.S (run.state (n + 1) ω).labels) →
      -- (H3)
      |run.sigma (n + 1) - 1| ≤ 2 * p.K.cEff →
      (∀ ω, InRealizationSpace p.Lam ω →
        IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
          (run.state (n + 1) ω).fields.drho ∧
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
          (fun x => (run.state (n + 1) ω).fields.h x i j)
          ((run.state (n + 1) ω).fields.dh i j)) ∧
        (∀ x, 0 < (run.state (n + 1) ω).fields.rho x) ∧
        (∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
          -(run.state (n + 1) ω).fields.h x) ∧
        ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels → ∀ ξ : PDE.Vec d,
            PDE.vecEuclideanNorm (PDE.matVecMul ((run.state (n + 1) ω).fields.h x) ξ) ≤
              (p.K.cEff / 2 * (1 - 2 ^ (-(((n + 1 : ℕ) : ℝ) + 1))) -
                  |(run.state (n + 1) ω).fields.rho x - 1|) *
                PDE.vecEuclideanNorm ξ) →
      -- (H4)
      (∀ ω, InRealizationSpace p.Lam ω → ∀ z, good p kit run (n + 1) z ω →
        GoodEventBounds p (holes p (run.state (n + 1) ω).labels) (n + 1) (run.sigma (n + 1))
          (run.state (n + 1) ω) ω z) →
      ∀ z, (∀ b ∈ Finset.Icc 9 (n + 1), ∃ Y : Ω → ℝ≥0∞, AEMeasurable Y P ∧
        (∀ᵐ ω ∂P, (X ⁻¹' coreHitEvent p kit run b z).indicator
            (fun ω => Moments1.sup_osc (closure (cube (latticePoint z) 1))
              (fun x => (run.state b (X ω)).fields.rho x) ^ (p.K.upsilon p.α : ℝ)) ω ≤
          (2 : ℝ≥0∞) ^ (p.K.upsilon p.α : ℝ) * ENNReal.ofReal ((2 * p.K.cShell) ^
            ((p.K.upsilon p.α : ℝ) * (contactCores p kit run b z (X ω) : ℝ))) * Y ω) ∧
        (∫⁻ ω, Y ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (p.S.r (b - 9) ^ ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8))) →
      densityMomentAt P (fun ω => (run.state (n + 1) (X ω)).fields.rho)
          (p.K.upsilon p.α) z ≤ ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α) := by
  have hstage := stage_facts_of_drafts h_update_a h_unit_trace_solution hd
  have hscales := forConstructionsK_moment_scales hd
  have h := ((hstage.and h_contact).and (hscales.and (forConstructionsK_context hd)))
  refine h.mono ?_
  intro p kit Ω _ P X h run n hrun hI hH1 _ hH2 _ hH3 _ z hchain
  obtain ⟨⟨hstage, hcontact⟩, ⟨hbh, hsq, h120, hR1⟩, ⟨hP, ⟨a, bs, henv, rfl, hX⟩, hDS⟩⟩ := h
  have hd0 : 0 < d := by omega
  have hH0 : 1 ≤ 2 * p.K.cShell := by linarith only [p.K.two_le_cShell]
  have hΥ : 0 < (p.K.upsilon p.α : ℝ) := Nat.cast_pos.mpr (by have := hDS.2.1; omega)
  -- the trivial state off the realization space
  have hoff : ∀ j ≤ n + 1, ∀ ω', ¬ InRealizationSpace p.Lam ω' →
      (run.state j ω').fields.rho = fun _ => 1 := by
    intro j hj ω' hω'
    rcases Nat.eq_zero_or_eq_succ_pred j with h0 | hs
    · subst h0
      rw [hrun.state_zero ω']
      rfl
    · have := (hrun.off (j - 1) (by omega) ω' hω').1
      rw [show j - 1 + 1 = j by omega] at this
      rw [this]
      rfl
  have hposall : ∀ j ≤ n + 1, ∀ ω' x, 0 < (run.state j ω').fields.rho x := by
    intro j hj ω' x
    by_cases hω' : InRealizationSpace p.Lam ω'
    · by_cases hjn : j ≤ n
      · exact ((hI j hjn).h3 ω' hω').2.2.1 x
      · have : j = n + 1 := by omega
        subst this
        exact (hH3 ω' hω').2.2.1 x
    · rw [hoff j hj ω' hω']
      exact one_pos
  have hLoc : ∀ j ≤ n + 1, IsLocalState p.Lam (p.S.m j) (12 * p.S.r j) (run.state j) := by
    intro j hj
    by_cases hjn : j ≤ n
    · exact (hI j hjn).h1_state.1
    · have : j = n + 1 := by omega
      subst this
      exact hH1.1
  have hMmeas : ∀ j ∈ Finset.Icc 9 (n + 1), AEMeasurable (fun ω => Moments1.sup_osc
      (closure (cube (latticePoint z) 1)) (fun x => (run.state j (realize a bs ω)).fields.rho x)) P := by
    intro j hj
    have hj' := (Finset.mem_Icc.mp hj).2
    exact aemeasurable_supOsc_of_local henv hX (hLoc j hj') (fun ω' => (hrun.state_representative j hj' ω').1)
      (hposall j hj') z
  have hct : ∀ j ∈ Finset.Icc 9 (n + 1), _ := fun j hj =>
    hcontact run j (Finset.mem_Icc.mp hj).1 (hrun.restrict (Finset.mem_Icc.mp hj).2)
      (fun i hi => hI i (by have := (Finset.mem_Icc.mp hj).2; omega)) z
  have hEW : ∀ j ∈ Finset.Icc 9 (n + 1), ∀ᵐ ω ∂P, realize a bs ω ∈ coreHitEvent p kit run j z →
      realize a bs ω ∈ contactEvent p kit run j z := by
    intro j hj
    obtain ⟨hj9, hjt⟩ := Finset.mem_Icc.mp hj
    filter_upwards [hX] with ω hω hmem
    refine core_hit_subset_contact_at hd0 z ?_ (hbh (j - 1)).1 (hbh (j - 1)).2 hmem
    have hlab := (hrun.step (j - 1) (by omega) (realize a bs ω) hω).2.1
    rw [show j - 1 + 1 = j by omega] at hlab
    have hnext : (RepairCtx.ofRun p (good p kit run) run (realize a bs ω)).nextLabels (j - 1) =
        (run.state j (realize a bs ω)).labels := hlab.symm
    rw [hnext]
    by_cases hjn : j ≤ n
    · exact ((hI j hjn).h2 _ hω).1
    · have : j = n + 1 := by omega
      subst this
      exact (hH2 _ hω).1
  have hex := fun m (hm : m ≤ n) ω (hω : InRealizationSpace p.Lam ω) =>
    hstage run m (hrun.restrict (by omega)) (fun i hi => hI i (by omega)) ω hω
  have : Nonempty (GroupBall d → InstallWitness d) :=
    ⟨fun _ => ⟨fun _ => 1, fun _ => 0, fun _ => 0⟩⟩
  choose! w hw using hex
  classical
  let χf : ℕ → Ω → PDE.Vec d → ℝ := fun j ω x =>
    if InRealizationSpace p.Lam (realize a bs ω) then
      (run.upd (j - 1) (realize a bs ω)).rho x / (run.state (j - 1) (realize a bs ω)).fields.rho x
    else 1
  let gf : ℕ → Ω → PDE.Vec d → ℝ := fun j ω x =>
    if InRealizationSpace p.Lam (realize a bs ω) then
      (RepairCtx.ofRun p (good p kit run) run (realize a bs ω)).gAll (j - 1)
        (w (j - 1) (realize a bs ω)) x
    else 1
  have hχ : ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ ω, ∀ x ∈ closure (cube (latticePoint z) 1),
      0 < χf j ω x ∧ |Real.log (χf j ω x)| ≤ chiLogBound p (j - 1) := by
    intro j h1 hjt ω x _
    by_cases hω : InRealizationSpace p.Lam (realize a bs ω)
    · simp only [χf, ite_eq_left hω]
      exact (hw (j - 1) (by omega) _ hω).2.2.1 x
    · simp only [χf, ite_eq_right hω]
      exact ⟨one_pos, by simpa using chiLogBound_nonneg p (j - 1)⟩
  have hg9 : ∀ j, j < 9 → ∀ ω, ∀ x ∈ closure (cube (latticePoint z) 1), gf j ω x = 1 := by
    intro j hj ω x _
    by_cases hω : InRealizationSpace p.Lam (realize a bs ω)
    · simp only [gf, ite_eq_left hω]
      exact gAll_eq_one_of_lt_eight _ (by omega) _ x
    · simp only [gf, ite_eq_right hω]
  have hgbd : ∀ j, 9 ≤ j → j ≤ n + 1 → ∀ ω, realize a bs ω ∉ coreHitEvent p kit run j z →
      ∀ x ∈ closure (cube (latticePoint z) 1), 0 < gf j ω x ∧
        gf j ω x ≤ (2 * p.K.cShell) ^ contactCores p kit run j z (realize a bs ω) ∧
        (gf j ω x)⁻¹ ≤ (2 * p.K.cShell) ^ contactCores p kit run j z (realize a bs ω) := by
    intro j hj9 hjt ω hnot x hx
    by_cases hω : InRealizationSpace p.Lam (realize a bs ω)
    · have hwj := hw (j - 1) (by omega) _ hω
      have := unit_factor_bound (p := p) (kit := kit) (run := run) hd0 hj9 (hsq (j - 1)) z
        (ω := realize a bs ω) (hwj.2.2.2 (by omega))
        (fun γ hγ co hco => admitted_core_radius_pos hd0 _ hγ hco) hH0
        (w (j - 1) (realize a bs ω)) hwj.1 hnot x hx
      simpa only [gf, ite_eq_left hω] using this
    · simp only [gf, ite_eq_right hω, inv_one]
      exact ⟨one_pos, one_le_pow₀ hH0, one_le_pow₀ hH0⟩
  have hrel : ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ ω, ∀ x ∈ closure (cube (latticePoint z) 1),
      (run.state j (realize a bs ω)).fields.rho x =
        χf j ω x * gf j ω x * (run.state (j - 1) (realize a bs ω)).fields.rho x := by
    intro j h1 hjt ω x _
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    by_cases hω : InRealizationSpace p.Lam (realize a bs ω)
    · simp only [χf, gf, ite_eq_left hω, Nat.add_sub_cancel]
      rw [(hw m (by omega) _ hω).2.1 x]
      have hne := (hposall m (by omega) (realize a bs ω) x).ne'
      field_simp
    · simp only [χf, gf, ite_eq_right hω, Nat.add_sub_cancel]
      rw [congrFun (hoff (m + 1) hjt _ hω) x, congrFun (hoff m (by omega) _ hω) x]
      norm_num
  have hmain := last_hit_density_moment_along (p := p) (kit := kit) (run := run) P (realize a bs)
    z (n + 1) hΥ (by linarith only [hH0])
    (fun j hj ω x => hposall j hj (realize a bs ω) x)
    (fun ω x => by rw [hrun.state_zero (realize a bs ω)]; rfl)
    hMmeas (fun j hj => (hct j hj).2.2.2.1) (fun j hj => (hct j hj).2.1)
    (fun j hj => (hct j hj).2.2.1) hEW
    (fun j h9 hjt q h1 h2 => (hct j (Finset.mem_Icc.mpr ⟨h9, hjt⟩)).2.2.2.2 q h1 h2)
    hchain χf gf (fun j => chiLogBound p (j - 1)) hχ
    (fun b => sum_Ioc_chiLogBound_le p b (n + 1)) hg9 hgbd hrel h120 hR1
  rw [Real.rpow_natCast] at hmain
  exact hmain

end IsotropicDrift.Construction

end
