/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Proofs.StructureIV.LimitField
public import IsotropicDrift.Proofs.Density.DensityScales
public import IsotropicDrift.Proofs.MomentsClose.ChiExplicit
import IsotropicDrift.Proofs.Structure.StateFacts
import IsotropicDrift.Foundations.RunObligations.InstallFactors
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Round

/-!
# Locally uniform convergence of the stage densities (Section 15)

Off the repair balls of date `j` the density is the updated one, `ρ_j = χ_j ρ_{j-1}`, with
`|log χ_j| ≤ l_j` and `l` summable. So, at a realization at which every unit cell is in contact
with only finitely many dates, `log ρ_n` converges locally uniformly and `ρ_n` converges locally
uniformly to a continuous positive function.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction.StructureIV

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
  {p : ConstructionParams d} {kit : Kit d} {run : Run d}

/-- Continuous positive functions whose logarithmic increments are summably bounded on every
ball, from some index on, converge locally uniformly to a continuous positive function. -/
theorem ivGood_of_log_steps {g : ℕ → PDE.Vec d → ℝ} (hc : ∀ n, Continuous (g n))
    (hp : ∀ n x, 0 < g n x) {l : ℕ → ℝ} (hl : Summable l)
    (h : ∀ N : ℕ, ∃ J : ℕ, ∀ n, J ≤ n → ∀ x : PDE.Vec d, ‖x‖ < N →
      |Real.log (g (n + 1) x / g n x)| ≤ l n) :
    IvGood g := by
  let L : ℕ → PDE.Vec d → ℝ := fun n x => Real.log (g n x)
  have hLc (n : ℕ) : Continuous (L n) := (hc n).log fun x => (hp n x).ne'
  have hS : CauchySeq fun n => ∑ k ∈ Finset.range n, l k :=
    hl.hasSum.tendsto_sum_nat.cauchySeq
  have hcauchy (N : ℕ) : UniformCauchySeqOn L atTop (Metric.ball (0 : PDE.Vec d) N) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨J, hJ⟩ := h N
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hS ε hε
    refine ⟨max J M, fun m hm n hn x hx => ?_⟩
    have key (m n : ℕ) (hm : max J M ≤ m) (hmn : m ≤ n) : dist (L m x) (L n x) < ε := by
      have h1 : dist (L m x) (L n x) ≤ ∑ k ∈ Finset.Ico m n, l k := by
        refine dist_le_Ico_sum_of_dist_le (f := fun k => L k x) hmn fun {k} hk _ => ?_
        have h2 := hJ k ((le_max_left J M).trans (hm.trans hk)) x (mem_ball_zero_iff.mp hx)
        rw [Real.log_div (hp _ x).ne' (hp _ x).ne'] at h2
        rw [dist_comm, Real.dist_eq]
        exact h2
      rw [Finset.sum_Ico_eq_sub _ hmn] at h1
      have h3 := hM n ((le_max_right J M).trans (hm.trans hmn)) m ((le_max_right J M).trans hm)
      rw [Real.dist_eq] at h3
      exact h1.trans_lt ((le_abs_self _).trans_lt h3)
    rcases le_total m n with hmn | hnm
    · exact key m n hm hmn
    · rw [dist_comm]
      exact key n m hn hnm
  have hmem (x : PDE.Vec d) : ∃ N : ℕ, x ∈ Metric.ball (0 : PDE.Vec d) N := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    exact ⟨N, mem_ball_zero_iff.mpr hN⟩
  have hpt (x : PDE.Vec d) : ∃ a, Tendsto (fun n => L n x) atTop (𝓝 a) := by
    obtain ⟨N, hN⟩ := hmem x
    exact cauchySeq_tendsto_of_complete ((hcauchy N).cauchySeq hN)
  choose f hf using hpt
  have hlu : TendstoLocallyUniformly L f atTop := by
    rw [← tendstoLocallyUniformlyOn_univ]
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x _ => ?_
    obtain ⟨N, hN⟩ := hmem x
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hN),
      (hcauchy N).tendstoUniformlyOn_of_tendsto fun y _ => hf y⟩
  have hfc : Continuous f := hlu.continuous (Frequently.of_forall hLc)
  let F : ℕ → C(PDE.Vec d, ℝ) := fun n => ⟨L n, hLc n⟩
  let Fl : C(PDE.Vec d, ℝ) := ⟨f, hfc⟩
  let E : C(ℝ, ℝ) := ⟨Real.exp, Real.continuous_exp⟩
  have hF : Tendsto F atTop (𝓝 Fl) :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr hlu
  have hE : Tendsto (fun n => E.comp (F n)) atTop (𝓝 (E.comp Fl)) :=
    ((ContinuousMap.continuous_postcomp E).tendsto Fl).comp hF
  have hexp := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hE
  have heq : (fun (n : ℕ) (x : PDE.Vec d) => (E.comp (F n)) x) = g := by
    funext n x
    exact Real.exp_log (hp n x)
  rw [heq] at hexp
  exact ⟨fun x => Real.exp (f x), Real.continuous_exp.comp hfc, fun x => Real.exp_pos _, hexp⟩

/-- A ball is covered by finitely many closed unit cells centred at integer points. -/
theorem iv_exists_cells (d N : ℕ) :
    ∃ F : Finset (Fin d → ℤ), ∀ x : PDE.Vec d, ‖x‖ < N →
      ∃ z ∈ F, x ∈ closure (cube (latticePoint z) 1) := by
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), fun x hx => ?_⟩
  let z : Fin d → ℤ := fun i => round (x i)
  have hz (i : Fin d) : |x i - (z i : ℝ)| ≤ 1 / 2 := abs_sub_round (x i)
  refine ⟨z, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
  · have hxi : |x i| < N := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans_lt hx
    have h1 := abs_le.mp (hz i)
    have h2 := abs_lt.mp hxi
    have h3 : (z i : ℝ) ≤ (N : ℝ) + 1 := by linarith only [h1.1, h2.2]
    have h4 : -((N : ℝ) + 1) ≤ (z i : ℝ) := by linarith only [h1.2, h2.1]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h4, by exact_mod_cast h3⟩
  · rw [Foundations.PoincareForms.cube_eq_metric_ball (latticePoint z) one_pos,
      closure_ball _ (by norm_num : (1 : ℝ) / 2 ≠ 0), Metric.mem_closedBall,
      dist_pi_le_iff (by norm_num)]
    intro i
    rw [Real.dist_eq]
    exact hz i

/-- Off the contact event of date `n + 1` the installed density is the updated one on the closed
unit cell: `ρ_{n+1} = ρ'_{n+1}` (consequence (f) of `d.install`, Section 15). -/
theorem iv_rho_eq_upd_off_contact (hrun : IsRun p kit P X run) (n : ℕ) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) {z : Fin d → ℤ}
    (hc : ω ∉ contactEvent p kit run (n + 1) z) :
    EqOn (run.state (n + 1) ω).fields.rho (run.upd n ω).rho
      (closure (cube (latticePoint z) 1)) := by
  have hQ : IsOpen (cube (latticePoint z) 1) := Foundations.PoincareForms.isOpen_cube _ _
  have hv := (hrun.representative (n + 1) ω).1.1
  have hu := (hrun.representative n ω).2.1
  refine EqOn.closure ?_ hv hu
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hQ hv.continuousOn hu.continuousOn
  obtain ⟨w, -, hInstall, -⟩ := (hrun.step n ω hω).2.2.2.2
  apply (ae_restrict_iff' hQ.measurableSet).mpr
  filter_upwards [hInstall] with x hx hxQ
  have hmiss : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
      x ∉ repairBall γ := by
    intro γ hγ hxγ
    apply hc
    refine ⟨γ, ?_, ⟨x, subset_closure hxQ, hxγ⟩⟩
    simpa only [Nat.add_sub_cancel] using hγ
  have hg := ((RepairCtx.ofRun p (good p kit run) run ω).installFactors_off_repairBalls
    kit n w hmiss).1
  rw [hx, hg, one_mul]
  rfl

/-- **Convergence at one realization** (Section 15): if every unit cell is in contact
with finitely many dates only (in the realization space) and `|log χ_n| ≤ l_n`, then `ρ_n`
converges locally uniformly to a continuous positive function. -/
theorem iv_ivGood_run (hrun : IsRun p kit P X run)
    (hI : ∀ n, InductionHypothesis p kit P X run n) (ω : Realization d)
    (hcontact : InRealizationSpace p.Lam ω →
      ∀ z : Fin d → ℤ, ∀ᶠ j in atTop, ω ∉ contactEvent p kit run j z)
    (hchi : InRealizationSpace p.Lam ω → ∀ n x,
      |Real.log ((run.upd n ω).rho x / (run.state n ω).fields.rho x)| ≤ chiLogBound p n) :
    IvGood fun n => (run.state n ω).fields.rho := by
  refine ivGood_of_log_steps (fun n => (hrun.representative n ω).1.1)
    (fun n => StructureInternal.rho_pos hrun (hI n) ω)
    (l := chiLogBound p) ?_ fun N => ?_
  · exact summable_of_sum_range_le (chiLogBound_nonneg p) (sum_chiLogBound_le p)
  by_cases hω : InRealizationSpace p.Lam ω
  · obtain ⟨F, hF⟩ := iv_exists_cells d N
    obtain ⟨J, hJ⟩ := eventually_atTop.mp
      ((eventually_all_finset F).mpr fun z _ => hcontact hω z)
    refine ⟨J, fun n hn x hx => ?_⟩
    obtain ⟨z, hz, hxz⟩ := hF x hx
    have heq := iv_rho_eq_upd_off_contact hrun n hω (hJ (n + 1) (hn.trans (Nat.le_succ n)) z hz)
    rw [heq hxz]
    exact hchi hω n x
  · refine ⟨0, fun n _ x _ => ?_⟩
    rw [StructureInternal.state_eq_initial_of_not_mem hrun hω (n + 1),
      StructureInternal.state_eq_initial_of_not_mem hrun hω n]
    have h1 : (State.initial : State d).fields.rho x = 1 := rfl
    rw [h1, div_one, Real.log_one, abs_zero]
    exact chiLogBound_nonneg p n

end IsotropicDrift.Construction.StructureIV

end
