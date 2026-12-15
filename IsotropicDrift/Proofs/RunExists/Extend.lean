/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Proofs.RunExists.Agree
import IsotropicDrift.Construction.Representative
import IsotropicDrift.Foundations.RunObligations.Prefix
import IsotropicDrift.Proofs.RunUnique.Mask

/-!
# One step of the recursion constructing a run (Section 6, Section 13)

From a run through stage `n` with `𝒮(i)`, `i ≤ n`, step `n` is chosen in three stages: the
update and the substep residuals at every realization of the realization space, the reference
scalar `σ_{n+1}`, and then the installed state. Off the realization space the choices are the
trivial ones prescribed by the run relation.
-/

public section

open MeasureTheory Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem existsrun_installRel_congr {c c' : RepairCtx d} (hp : c.p = c'.p)
    (hω : c.ω = c'.ω) {n : ℕ} (hst : c.st n = c'.st n) (hup : c.upd n = c'.upd n)
    (hadm : c.admitted n = c'.admitted n) (hlabels : c.newLabels n = c'.newLabels n)
    (kit : Kit d) (F : FieldPair d) : c.InstallRel kit n F ↔ c'.InstallRel kit n F := by
  have hm : c.p.S.m (n + 1) = c'.p.S.m (n + 1) := by rw [hp]
  have hz (γ : GroupBall d) : c.zeta n γ = c'.zeta n γ := by
    funext x
    simp only [RepairCtx.zeta, hp, hst]
  have hcur (γ : GroupBall d) (w : InstallWitness d) : c.current n γ w = c'.current n γ w := by
    funext x
    simp only [RepairCtx.current, RepairCtx.aNew, RepairCtx.eNew, RepairCtx.theta,
      RepairCtx.phi, hm, hp, hω, hst, hup]
  simp only [RepairCtx.InstallRel, RepairCtx.IsWitness, RepairCtx.IsUnitSolution,
    RepairCtx.aNew, RepairCtx.eNew, RepairCtx.theta, RepairCtx.phi, hz,
    RepairCtx.gAll, RepairCtx.hAddAll, RepairCtx.gGroup, RepairCtx.haddGroup,
    RepairCtx.pGroup, hcur, RepairCtx.nextLabels, hm, hp, hω, hst, hup, hadm, hlabels]

/-- A run through stage `n` with `𝒮(i)`, `i ≤ n`, extends to a run through stage `n + 1`,
given the solvability of the update and of the installation and the existence of the next
reference scalar. -/
theorem existsrun_extend {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
    (hupd : ∀ (run : Run d) (n : ℕ), IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∃ (upd : FieldPair d) (f : ℕ → PDE.Vec d → PDE.Vec d),
          UpdateRel p kit n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd f)
    (hsigma : ∀ (run : Run d) (n : ℕ), IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n →
      ∃ σ : ℝ, IsMeanReferenceScalar P (cube 0 (p.S.r (n + 1)))
        (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω)) (X ω)
          (run.sigma n) (cube 0 (p.S.r (n + 1)))) σ)
    (hinstall : ∀ (run : Run d) (n : ℕ), IsRunUpTo p kit P X run n →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∃ next : FieldPair d,
          (RepairCtx.ofRun p (good p kit run) run ω).InstallRel kit n next)
    (r : Run d) (n : ℕ) (hr : IsRunUpTo p kit P X r n)
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X r i) :
    ∃ r' : Run d, ExistsRunAgree n r r' ∧ IsRunUpTo p kit P X r' (n + 1) := by
  classical
  -- the update and the substep residuals
  have hq (ω : Realization d) : ∃ q : FieldPair d × (ℕ → PDE.Vec d → PDE.Vec d),
      q.1.IsRepresentative ∧
      (InRealizationSpace p.Lam ω → UpdateRel p kit n (r.sigma n)
        ((RepairCtx.ofRun p (good p kit r) r ω).mask n) (r.state n ω) ω q.1 q.2) ∧
      (¬ InRealizationSpace p.Lam ω → q = (FieldPair.one, fun _ _ => 0)) := by
    by_cases hω : InRealizationSpace p.Lam ω
    · obtain ⟨u, f, h⟩ := hupd r n hr (hI n le_rfl) ω hω
      exact ⟨(u, f), h.1, fun _ => h, fun h' => absurd hω h'⟩
    · exact ⟨_, FieldPair.one_isRepresentative, fun h => absurd h hω, fun _ => rfl⟩
  choose q hqrep hqrel hqoff using hq
  -- the next reference scalar
  obtain ⟨σ, hσ⟩ := hsigma r n hr (hI n le_rfl)
  let r₁ : Run d :=
    { sigma := Function.update r.sigma (n + 1) σ
      state := r.state
      upd := Function.update r.upd n (fun ω => (q ω).1)
      subResid := Function.update r.subResid n (fun ω => (q ω).2) }
  have h01 : ExistsRunAgree n r r₁ :=
    { sigma := fun j hj => (Function.update_of_ne (by omega) _ _).symm
      state := fun _ _ => rfl
      upd := fun j hj => (Function.update_of_ne (by omega) _ _).symm
      subResid := fun j hj => (Function.update_of_ne (by omega) _ _).symm }
  have hr₁ : IsRunUpTo p kit P X r₁ n := h01.isRunUpTo hr
  have hup₁ : r₁.upd n = fun ω => (q ω).1 := Function.update_self _ _ _
  have hsub₁ : r₁.subResid n = fun ω => (q ω).2 := Function.update_self _ _ _
  have hstep₁ : ∀ ω, InRealizationSpace p.Lam ω →
      updateStepRel p kit (good p kit r₁) r₁ n ω := by
    intro ω hω
    have hm := RepairCtx.mask_congr_prefix
      (c := RepairCtx.ofRun p (good p kit r) r ω)
      (c' := RepairCtx.ofRun p (good p kit r₁) r₁ ω) (n := n) rfl rfl
      (fun j hj => congrFun (h01.state j hj) ω)
      (fun j hj => funext fun z => congrFun (congrFun (h01.good_eq p kit j hj) z) ω)
      (fun j hj => congrFun (h01.upd j hj) ω)
    unfold updateStepRel
    rw [← hm, ← h01.sigma n le_rfl, hup₁, hsub₁]
    exact hqrel ω hω
  have hI₁ : ∀ i ≤ n, InductionHypothesis p kit P X r₁ i :=
    fun i hi => h01.inductionHypothesis hi (hI i hi)
  -- the installed state
  have hs (ω : Realization d) : ∃ s : State d, s.fields.IsRepresentative ∧
      (InRealizationSpace p.Lam ω →
        s.labels = (r₁.state n ω).labels ∪
            (RepairCtx.ofRun p (good p kit r₁) r₁ ω).newLabels n ∧
          s.pending = (RepairCtx.ofRun p (good p kit r₁) r₁ ω).pendingNext n ∧
          (RepairCtx.ofRun p (good p kit r₁) r₁ ω).InstallRel kit n s.fields) ∧
      (¬ InRealizationSpace p.Lam ω → s = State.initial) := by
    by_cases hω : InRealizationSpace p.Lam ω
    · obtain ⟨next, h⟩ := hinstall r₁ n hr₁ hI₁ hstep₁ ω hω
      exact ⟨⟨next, _, _⟩, h.1, fun _ => ⟨rfl, rfl, h⟩, fun h' => absurd hω h'⟩
    · exact ⟨State.initial, FieldPair.one_isRepresentative, fun h => absurd h hω,
        fun _ => rfl⟩
  choose s hsrep hsrel hsoff using hs
  let r₂ : Run d := { r₁ with state := Function.update r₁.state (n + 1) s }
  have h12 : ExistsRunAgree n r₁ r₂ :=
    { sigma := fun _ _ => rfl
      state := fun j hj => (Function.update_of_ne (by omega) _ _).symm
      upd := fun _ _ => rfl
      subResid := fun _ _ => rfl }
  have hr₂ : IsRunUpTo p kit P X r₂ n := h12.isRunUpTo hr₁
  have hnew : r₂.state (n + 1) = s := Function.update_self _ _ _
  refine ⟨r₂, h01.trans h12, ?_⟩
  refine
    { state_zero := hr₂.state_zero
      sigma_zero := hr₂.sigma_zero
      sigma_succ := fun m hm => ?_
      step := fun m hm ω hω => ?_
      off := fun m hm ω hω => ?_
      state_representative := fun m hm ω => ?_
      upd_representative := fun m hm ω => ?_ }
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact hr₂.sigma_succ m hm
    · have hσ' : r₂.sigma (m + 1) = σ := Function.update_self _ _ _
      unfold IsStepReferenceScalar
      rw [← (h01.trans h12).state m le_rfl, ← (h01.trans h12).sigma m le_rfl, hσ']
      exact hσ
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact hr₂.step m hm ω hω
    · let c := RepairCtx.ofRun p (good p kit r₁) r₁ ω
      let c' := RepairCtx.ofRun p (good p kit r₂) r₂ ω
      have hc : c.PrefixAEEq m c' :=
        { p := rfl
          ω := rfl
          st := fun j hj => by
            have h : c.st j = c'.st j := congrFun (h12.state j hj) ω
            rw [h]
            exact State.AEEq.rfl _
          good := fun j hj => by
            funext z
            exact congrFun (congrFun (h12.good_eq p kit j hj) z) ω
          upd := fun j _ => FieldPair.AEEq.rfl _ }
      have hu : (c.upd m).AEEq (c'.upd m) := FieldPair.AEEq.rfl _
      have hst : c.st m = c'.st m := congrFun (h12.state m le_rfl) ω
      obtain ⟨hl, hpend, hinst⟩ := hsrel ω hω
      refine ⟨?_, ?_, ?_, ?_⟩
      · change UpdateRel p kit m (r₁.sigma m) (c'.mask m) (r₂.state m ω) ω (r₁.upd m ω)
          (r₁.subResid m ω)
        rw [← hc.mask_eq, ← h12.state m le_rfl]
        exact hstep₁ ω hω
      · change (r₂.state (m + 1) ω).labels = (r₂.state m ω).labels ∪ c'.newLabels m
        rw [hnew, ← h12.state m le_rfl, ← hc.newLabels_eq hu]
        exact hl
      · change (r₂.state (m + 1) ω).pending = c'.pendingNext m
        rw [hnew, ← hc.pendingNext_eq hu]
        exact hpend
      · change c'.InstallRel kit m (r₂.state (m + 1) ω).fields
        rw [hnew]
        exact (existsrun_installRel_congr (c := c) (c' := c') rfl rfl hst rfl
          (hc.admitted_eq hu) (hc.newLabels_eq hu) kit _).mp hinst
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact hr₂.off m hm ω hω
    · refine ⟨?_, ?_, fun ν => ?_⟩
      · rw [hnew]
        exact hsoff ω hω
      · change r₁.upd m ω = FieldPair.one
        rw [hup₁]
        exact congrArg Prod.fst (hqoff ω hω)
      · change r₁.subResid m ω ν =ᵐ[volume] 0
        rw [hsub₁]
        change (q ω).2 ν =ᵐ[volume] 0
        rw [hqoff ω hω]
        exact EventuallyEq.rfl
  · rcases Nat.le_succ_iff.mp hm with hm | rfl
    · exact hr₂.state_representative m hm ω
    · rw [Nat.succ_eq_add_one, hnew]
      exact hsrep ω
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact hr₂.upd_representative m hm ω
    · change (r₁.upd m ω).IsRepresentative
      rw [hup₁]
      exact hqrep ω

end IsotropicDrift.Construction

end
