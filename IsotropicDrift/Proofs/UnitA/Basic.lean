/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Frozen.Defs.ShiftField
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UnitA.Cutoff
import IsotropicDrift.Proofs.UnitA.Deterministic
import IsotropicDrift.Proofs.UnitA.LocalHarnack
import IsotropicDrift.Proofs.UpdateSolve.CloseOffMask
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded

/-!
# `l.unit`: solution and positivity

Lemma `l.unit` (Section 13), first half: for every admitted group the
unit-trace problem has exactly one solution (a.e. on `W_γ`), it has a continuous
representative, and every continuous solution is in `W^{1,2d}_loc(W_γ)` and positive. The
update of step `n` enters through Proposition `p.update`(a), taken as a hypothesis.

Boundary regularity (Section 13, last two sentences) is not used.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A deterministic statement about the parameters holds under the construction prefix. -/
private theorem forConstructionsK_of_forParameters {Q : ConstructionParams d → Prop}
    (h : ForParameters Q) : ForConstructionsK fun p _ _ _ _ _ => Q p := by
  intro κ
  unfold ForParameters EventuallyDim EventuallyScales at *
  iterate 8
    refine h.mono fun _ h => ?_
  intro K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd
  refine (h K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd).mono fun _ hm => ?_
  refine hm.mono fun _ hη S hS Lam hL1 hL2 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  exact hη S hS Lam hL1 hL2

/-- The base constant `c₀` of the contrast is eventually below any positive number. -/
private theorem forHierarchyScales_c0_le {ε : ℝ} (hε : 0 < ε) :
    ForHierarchyScales d fun K _ _ => K.c0 ≤ ε := by
  unfold ForHierarchyScales EventuallyDim EventuallyScales
  iterate 7
    refine Eventually.of_forall fun _ => ?_
  have h : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ ε := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hε)
  refine h.mono fun c0 hc0 K _ _ _ _ h0 E _ _ _ α _ _ => ?_
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ =>
    show K.c0 ≤ ε by rwa [h0]

/-- **Lemma `l.unit`, solution and positivity** (Section 13). For
`t = n + 1 ≥ 9` under `𝒮(i)`, `i ≤ n`, with the update of step `n` given, for every admitted
group `γ`: the unit-trace problem has a solution which is continuous and in
`W^{1,2d}_loc(W_γ)`; it has exactly one solution a.e. on `W_γ`; and every continuous solution
is in `W^{1,2d}_loc(W_γ)` and positive. The hypothesis `h_update_a` is Proposition
`p.update`(a) (Section 4). -/
theorem unit_solution_basic_of_inputs (hd : 3 ≤ d)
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
            OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff))) :
    ∃ cS : ℝ, 2 ≤ cS ∧ ∃ _C : ℝ,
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
              ∀ x ∈ repairBall γ, 0 < u x := by
  obtain ⟨c₂, hc₂, hc₂', hsolve⟩ := unit_solution_of_facts d hd
  have hscales := (unit_local_harnack hd).and
    (forHierarchyScales_c0_le (d := d) (ε := min 1 ((c₂ / 4) ^ 2))
      (lt_min one_pos (by positivity)))
  have hK := h_update_a.and (forConstructionsK_of_forParameters (unit_group_cutoff (d := d)))
  refine ⟨2, le_rfl, 0, ForConstructionsK.of_env hK _ hscales ?_⟩
  intro κ p kit Ω _ P _ a bs _ _ _ hηc hL1 hL2 _ _ _ _ _ _ hΦ hΨ _ run n hn hrun hI hupd
    ω hω c hc γ hγ
  obtain ⟨hharnack, hc0⟩ := hΦ
  obtain ⟨hua, hcut⟩ := hΨ
  subst hc
  have hIn := hI n le_rfl
  have hst : IsAdmissibleHierarchy p.S n (run.state n ω).labels ∧
      LabelCountFive p.S (run.state n ω).labels := hIn.h2 ω hω
  obtain ⟨hR, hθc, hθ1, hθ0⟩ := hcut (RepairCtx.ofRun p (good p kit run) run ω) rfl n hn
    hst.1 hst.2 γ hγ
  obtain ⟨-, -, hskew, hχ, -⟩ := (hua run n hrun hI hupd).2.2.2 ω hω
  have hρ (x : PDE.Vec d) : 0 < (run.upd n ω).rho x := by
    have hρn : 0 < (run.state n ω).fields.rho x := (hIn.h3 ω hω).2.2.1 x
    have h := mul_pos (hχ x) hρn
    rwa [div_mul_cancel₀ _ hρn.ne'] at h
  have hΛ : p.Lam ≤ 1 + p.K.c0 := hL2.trans (add_le_add_right hηc.le 1)
  have hell := hω.ae_isEllipticMatrix hL1
  have hclose : ∀ᵐ y ∂(volume : Measure (PDE.Vec d)), OpNormLe (ω.a y - 1) (c₂ / 4) := by
    filter_upwards [hell] with y hy
    exact opNormLe_sub_one_of_isEllipticMatrix hy hΛ (hc0.trans (min_le_left _ _))
      (by positivity) (hc0.trans (min_le_right _ _))
  have hcoer : ∀ᵐ y ∂(volume : Measure (PDE.Vec d)), ∀ ξ : PDE.Vec d,
      PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (ω.a y) ξ) :=
    hω.2.1.mono fun _ hy ξ => (hy ξ).1
  exact hsolve (RepairCtx.ofRun p (good p kit run) run ω) n γ hω.1 hcoer hclose
    (hω.2.2 _) (hupd ω hω).1 hρ hskew hR hθc hθ1 hθ0 hharnack

end IsotropicDrift.Construction

end
