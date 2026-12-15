/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.KitObstacle
import IsotropicDrift.Proofs.Moments2.Scales
import IsotropicDrift.Proofs.Moments2.Root
import IsotropicDrift.Proofs.Moments2.Anchor
import IsotropicDrift.Proofs.Moments2.AnchorBound
import IsotropicDrift.Proofs.Moments2.Obstacle
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# Step 2 of the proof of `p.moments`: the anchor (Section 14)

At every date `b = m+1 ≤ t = n+1`, `b ≥ 9`, and for every hit core there is `x_A` on
`∂B_{3.7 r_core}(y)` outside `𝒦_{b-1}`, inside `W_γ`, outside the balls `B̄_{3.5 r}` of all cores
of `γ` and in no other repair ball, with `|ρ'_b(x_A) - 1| ≤ c_eff`,
`g^{(b)}_all(x_A)^{±1} ≤ H₀^{N^core}` and `|f(x_A)| ≤ log(2H₀^{N^core})`, `f = log ρ_b`; and
there is `p_obs ∈ □̄_z` with `|f(p_obs)| = log M_b`. Both points lie in `B_{4 r_core}(y)`.

Conditional on the closeness clause of the statement `p.update`(a) and on clause (i) of the statement
`l.unit`, written out as hypotheses. `H₀ = 2 C_shell`.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Step 2, the anchor** (Section 14). -/
theorem mom_step_two_anchor (hd : 3 ≤ d)
    (h_update : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ᵐ x ∂(volume : Measure (Vec d)),
          x ∉ dilatedSet p n (run.state n ω).labels 4 →
            |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤
              p.K.cEff * 2 ^ (-((n : ℝ) + 4)))
    (h_unit : ∃ cS : ℝ, ForConstructionsK fun p kit _ _ P X =>
      cS ≤ p.K.cShell → ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ γ ∈ c.admitted n, ∀ (u : Vec d → ℝ) (du : Vec d → Vec d),
          c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
          ∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ,
              closedEBall co.center (3.5 * co.radius),
            ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
              u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      -- (H2) at `t = n + 1`
      (∀ ω, InRealizationSpace p.Lam ω →
        IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
          LabelCountFive p.S (run.state (n + 1) ω).labels) →
      -- (H3) at `t = n + 1`, the positivity used here
      (∀ ω, InRealizationSpace p.Lam ω → ∀ x, 0 < (run.state (n + 1) ω).fields.rho x) →
      ∀ m : ℕ, 8 ≤ m → m ≤ n → ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
      ∀ γ ∈ c.admitted m, ∀ ξ ∈ γ.ancestry, ∀ co ∈ ξ.ancestry, ∀ z : Fin d → ℤ,
        (closure (cube (latticePoint z) 1) ∩ eBall co.center (3.65 * co.radius)).Nonempty →
        (∃ xA : Vec d,
          vecEuclideanNorm (xA - co.center) = 3.7 * co.radius ∧
          xA ∈ eBall co.center (4 * co.radius) ∧
          xA ∉ oldObstacle p (run.state m ω).labels ∧
          xA ∈ repairBall γ ∧
          (∀ co' ∈ groupCores γ, xA ∉ closedEBall co'.center (3.5 * co'.radius)) ∧
          (∀ γ' ∈ c.admitted m, γ' ≠ γ → xA ∉ repairBall γ') ∧
          |(run.upd m ω).rho xA - 1| ≤ p.K.cEff ∧
          (∃ w : GroupBall d → InstallWitness d,
            (∀ γ' ∈ c.admitted m, c.IsWitness m γ' (w γ')) ∧
            (run.state (m + 1) ω).fields.rho xA = c.gAll m w xA * (run.upd m ω).rho xA ∧
            ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ c.gAll m w xA ∧
            c.gAll m w xA ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) ∧
          |Real.log ((run.state (m + 1) ω).fields.rho xA)| ≤
            Real.log (2 * (2 * p.K.cShell) ^ (groupCores γ).ncard)) ∧
        ∃ pobs ∈ closure (cube (latticePoint z) 1),
          pobs ∈ eBall co.center (4 * co.radius) ∧
          (∀ x ∈ closure (cube (latticePoint z) 1),
            |Real.log ((run.state (m + 1) ω).fields.rho x)| ≤
              |Real.log ((run.state (m + 1) ω).fields.rho pobs)|) ∧
          IsGreatest ((fun x => max ((run.state (m + 1) ω).fields.rho x)
              ((run.state (m + 1) ω).fields.rho x)⁻¹) '' closure (cube (latticePoint z) 1))
            (max ((run.state (m + 1) ω).fields.rho pobs)
              ((run.state (m + 1) ω).fields.rho pobs)⁻¹) ∧
          |Real.log ((run.state (m + 1) ω).fields.rho pobs)| =
            Real.log (max ((run.state (m + 1) ω).fields.rho pobs)
              ((run.state (m + 1) ω).fields.rho pobs)⁻¹) := by
  obtain ⟨cS, h_unit⟩ := h_unit
  intro κ
  have h1 := h_update κ
  have h2 := h_unit κ
  have h3 := mom_obstacle_inclusions hd
  have h4 : EventuallyDim d fun K _ => K.cEff ≤ 1 ∧ cS ≤ K.cShell :=
    eventuallyDim_of_cEff_cShell one_pos
  unfold ForHierarchyScales at h3
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_)
    (eventuallyDim_and h1 (eventuallyDim_and h2 (eventuallyDim_and h3 h4)))
  obtain ⟨h1, h2, h3, _, hcS⟩ := h
  obtain ⟨M, hM⟩ := mom_scale_thresholds K hd hα
  have e1 := h1 α hα hαd
  have e2 := h2 α hα hαd
  have e3 := h3 α hα hαd
  unfold EventuallyScales at e1 e2 e3 ⊢
  filter_upwards [e1, e2, e3, eventually_ge_atTop M] with mb a1 a2 a3 hmb
  filter_upwards [a1, a2, a3] with η b1 b2 b3
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2 hpos
    m hm8 hmn ω hω c hc γ hγ ξ hξ co hco z hit
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  subst hc
  set c := RepairCtx.ofRun p (good p kit run) run ω with hc
  have hd0 : 0 < d := by omega
  obtain ⟨_, _, hC, hD, _, _⟩ := hM S (hS ▸ hmb)
  have hstep := hrun.step m (by omega) ω hω
  have hrunm : IsRunUpTo p kit P (realize a bs) run m := hrun.restrict (by omega)
  have hIHm : ∀ i ≤ m, InductionHypothesis p kit P (realize a bs) run i :=
    fun i hi => hIH i (by omega)
  have hupdrel : ∀ ω, InRealizationSpace p.Lam ω →
      updateStepRel p kit (good p kit run) run m ω :=
    fun ω hω => (hrun.step m (by omega) ω hω).1
  have hHb : IsAdmissibleHierarchy S (m + 1) (run.state (m + 1) ω).labels := by
    rcases Nat.lt_or_ge m n with hlt | hge
    · exact ((hIH (m + 1) (by omega)).h2 ω hω).1
    · obtain rfl : m = n := by omega
      exact (hH2 ω hω).1
  have hposb : ∀ x, 0 < (run.state (m + 1) ω).fields.rho x := by
    rcases Nat.lt_or_ge m n with hlt | hge
    · exact ((hIH (m + 1) (by omega)).h3 ω hω).2.2.1
    · obtain rfl : m = n := by omega
      exact hpos ω hω
  have hnew : (⟨ξ.center, ξ.radius, m + 1⟩ : Label d) ∈ (run.state (m + 1) ω).labels := by
    rw [hstep.2.1]
    exact Or.inr ⟨γ, hγ, ξ, hξ, rfl⟩
  have hlab : cRad d * ξ.radius ≤ S.r m ^ (-(2.25 * K.tau α)) * S.r (m + 1) :=
    (hHb.2.2.1 _ hnew).2
  have hball := mom_core_ball hd0 c hγ hξ hco (hC m) (hD m) hlab
  obtain ⟨_, hgc, hcore⟩ := mom_hit_data c hγ hξ hco
  have hrc : 0 < co.radius := lt_of_lt_of_le (mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (by exact_mod_cast hd0))) (mom_core_radius_large hd0 c hcore)
  have hsub4 (x : Vec d) (hx : vecEuclideanNorm (x - co.center) ≤ 3.7 * co.radius) :
      x ∈ eBall co.center (4 * co.radius) := by
    change vecEuclideanNorm (x - co.center) < 4 * co.radius
    linarith only [hx, hrc]
  obtain ⟨xA, hxA, hout⟩ := mom_exists_anchor hd c hγ hgc
  have hxrep : xA ∈ repairBall γ :=
    hball.2.2.2 (hball.2.2.1 (hball.2.1 (show xA ∈ closedEBall co.center (3.7 * co.radius)
      from hxA.le)))
  have hxco : ∀ co' ∈ groupCores γ, xA ∉ closedEBall co'.center (3.5 * co'.radius) :=
    fun co' hco' => mom_anchor_off_cores hd0 c hγ hgc hxA hco'
  have hHm := ((hIHm m le_rfl).h2 ω hω).1
  have h3m := (hIHm m le_rfl).h3 ω hω
  obtain ⟨hK, hU, hW, _, _⟩ := b3 S hS m (run.state m ω).labels hHm
  have hρ' : Continuous (run.upd m ω).rho :=
    (hrun.upd_representative m (by omega) ω).1
  have hx1 : |(run.upd m ω).rho xA - 1| ≤ K.cEff :=
    mom_updated_at_anchor hd0 (p := p) (n := m) (run.state m ω) (run.upd m ω) hHm hK hU hW
      hρ' h3m.2.2.2.2
      (b1 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run m hrunm hIHm
        hupdrel ω hω) hout
  have hunit := b2 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit hcS run m hm8
    hrunm hIHm hupdrel ω hω c hc γ hγ
  obtain ⟨w, hw, hval, hg1, hg2, _, hlog⟩ := mom_anchor_bound c kit (n := m)
    hstep.2.2.2 hρ' hγ hunit hxrep hxco hx1
  have hρb : Continuous (run.state (m + 1) ω).fields.rho :=
    (hrun.state_representative (m + 1) (by omega) ω).1
  obtain ⟨pobs, hpobs, hmax, hgr, heq⟩ := mom_observation_point hρb hposb z
  have hpob4 : pobs ∈ eBall co.center (4 * co.radius) := by
    refine hsub4 pobs (le_of_lt ?_)
    exact mom_unit_cube_subset_core hd0 c hcore hit hpobs
  exact ⟨⟨xA, hxA, hsub4 xA hxA.le, hout, hxrep, hxco,
    fun γ' hγ' hne => mom_anchor_off_groups c hγ hγ' hne hxrep, hx1,
    ⟨w, hw, hval, hg1, hg2⟩, hlog⟩, pobs, hpobs, hpob4, hmax, hgr, heq⟩

end IsotropicDrift.Construction

end
