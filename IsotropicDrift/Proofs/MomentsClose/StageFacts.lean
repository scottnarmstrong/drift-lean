/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Proofs.MomentsClose.ChiExplicit
import IsotropicDrift.Proofs.MomentsClose.VextPrefix
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.InductionStep.CutoffSupport
import IsotropicDrift.Proofs.InductionStep.InstallFactorsRegular
import IsotropicDrift.Proofs.Density.Context
import IsotropicDrift.Proofs.Probability.GoodEvent

/-! # The pointwise installation identity at one stage (Section 13, Section 14)

Under the construction prefix, the statements `update_a` and `unit_trace_solution` give, for every
realization of the realization space and every step `m`: witnesses of the unit-trace problems
such that `ρ_{m+1} = g_all ρ'_{m+1}` holds at every point (`InstallRel` gives it almost
everywhere; `g_all` is continuous and positive, `continuous_pos_gAll`, and `ρ_{m+1}`, `ρ'_{m+1}` are
continuous representatives); `g_all = 1` for `m < 8`; the explicit bound `|log χ_m| ≤ l_m` with
`χ_m = ρ'_{m+1}/ρ_m` (`chi_log_le_explicit`, using `vext_volume_pos`); and the clause (i) of
`l.unit` for the groups admitted at step `m`.

The inputs are the statements `update_a` and `unit_trace_solution`
, repeated verbatim.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem admitted_eq_empty_close (c : RepairCtx d) {n : ℕ} (hn : n < 8) :
    c.admitted n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro γ hγ
  change 9 ≤ n + 1 ∧ _ at hγ
  omega

/-- For `m < 8` no group is admitted and `g_all = 1`. -/
theorem gAll_eq_one_of_lt_eight (c : RepairCtx d) {m : ℕ} (hm : m < 8)
    (w : GroupBall d → InstallWitness d) (x : PDE.Vec d) : c.gAll m w x = 1 := by
  simp only [RepairCtx.gAll, admitted_eq_empty_close c hm, finprod_mem_empty]

/-- The stage facts of the installation under the statements `update_a` and `unit_trace_solution`. -/
theorem stage_facts_of_drafts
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
    (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ m : ℕ,
      IsRunUpTo p kit P X run (m + 1) → (∀ i ≤ m, InductionHypothesis p kit P X run i) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      ∃ w : GroupBall d → InstallWitness d,
        (∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted m,
          (RepairCtx.ofRun p (good p kit run) run ω).IsWitness m γ (w γ)) ∧
        (∀ x, (run.state (m + 1) ω).fields.rho x =
          (RepairCtx.ofRun p (good p kit run) run ω).gAll m w x * (run.upd m ω).rho x) ∧
        (∀ x, 0 < (run.upd m ω).rho x / (run.state m ω).fields.rho x ∧
          |Real.log ((run.upd m ω).rho x / (run.state m ω).fields.rho x)| ≤ chiLogBound p m) ∧
        (8 ≤ m → ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted m,
          ∀ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
            (RepairCtx.ofRun p (good p kit run) run ω).IsUnitSolution m γ u du →
            ContinuousOn u (repairBall γ) →
            ∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius),
              ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
                u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) := by
  obtain ⟨cS, -, _, h_unit⟩ := h_unit_trace_solution
  have hvext := forConstructionsK_vext_volume_pos hd
  have h := (h_update_a.and h_unit).and ((forConstructionsK_cShell_ge cS).and
    ((forConstructionsK_of_forParameters forParameters_zeta_eq_zero_of_far).and
      ((forConstructionsK_context hd).and hvext)))
  refine h.mono ?_
  intro p kit Ω _ P X h run m hrun hI ω hω
  obtain ⟨⟨hua, hunit⟩, hcS, hfar, ⟨-, -, hS⟩, hvol⟩ := h
  have hrunm := hrun.restrict (Nat.le_succ m)
  have hupd : ∀ ω, InRealizationSpace p.Lam ω →
      updateStepRel p kit (good p kit run) run m ω :=
    fun ω hω => (hrun.step m (Nat.lt_succ_self m) ω hω).1
  obtain ⟨-, -, -, hrep, w, hw, hrho, -⟩ := hrun.step m (Nat.lt_succ_self m) ω hω
  have hIn := hI m le_rfl
  have hupr := hrun.upd_representative m (Nat.lt_succ_self m) ω
  have hua' := (hua run m hrunm hI hupd).2.2.2 ω hω
  let c : RepairCtx d := RepairCtx.ofRun p (good p kit run) run ω
  have hρeq : ∀ x, (run.state (m + 1) ω).fields.rho x = c.gAll m w x * (run.upd m ω).rho x := by
    by_cases hm8 : m < 8
    · have hg : c.gAll m w = fun _ => 1 := funext (gAll_eq_one_of_lt_eight c hm8 w)
      have hcont : Continuous (fun x => c.gAll m w x * (run.upd m ω).rho x) := by
        rw [hg]
        exact continuous_const.mul hupr.1
      exact fun x => congrFun ((hrep.1.ae_eq_iff_eq (μ := volume) hcont).mp hrho) x
    · have hm8' : 8 ≤ m := Nat.le_of_not_lt hm8
      have hzero : ∀ γ ∈ c.admitted m, ∀ x,
          1.49 * γ.radius < PDE.vecEuclideanNorm (x - γ.center) → c.zeta m γ x = 0 :=
        hfar c rfl m hm8' (hIn.h2 ω hω).1
      have hupos : ∀ γ ∈ c.admitted m, ∀ x ∈ repairBall γ, 0 < (w γ).u x := by
        intro γ hγ
        exact ((hunit hcS run m hm8' hrunm hI hupd ω hω c rfl γ hγ).2.2 (w γ).u (w γ).du
          (hw γ hγ).1 (hw γ hγ).2.1).2.1
      have hg := c.continuous_pos_gAll m (by omega) w hzero
        (fun γ hγ => (hw γ hγ).2.1) hupos
      exact fun x => congrFun ((hrep.1.ae_eq_iff_eq (μ := volume) (hg.1.mul hupr.1)).mp hrho) x
  refine ⟨w, hw, hρeq, ?_, ?_⟩
  · obtain ⟨-, -, -, hpos, hAB, -⟩ := hua'
    intro x
    exact ⟨hpos x, chi_log_le_explicit hd hS m (hvol m _ (hIn.h2 ω hω).1) ⟨hpos, hAB⟩ x⟩
  · intro hm8' γ hγ u du hu hcu
    exact ((hunit hcS run m hm8' hrunm hI hupd ω hω c rfl γ hγ).2.2 u du hu hcu).2.2.1

end IsotropicDrift.Construction

end
