/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelInstall.Main
public import IsotropicDrift.Proofs.RecordsBorelInstall.Fields
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RecordsBorelInstall.Windows
import IsotropicDrift.Proofs.RecordsBorelInstall.LocalFinite
import IsotropicDrift.Proofs.RecordsBorelGroups.Export
import IsotropicDrift.Proofs.RecordsBorelGroups.Main
import IsotropicDrift.Proofs.RecordsBorelGroups.StateMarks
import IsotropicDrift.Proofs.RecordsBorelGroups.HierarchyCover
import IsotropicDrift.Proofs.RecordsBorelClose.Finite
import IsotropicDrift.Proofs.RecordsBorelClose.Dilated
import IsotropicDrift.Proofs.RecordsBorelClose.WindowEq
import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.InductionStep.Scales
import IsotropicDrift.Proofs.SweepInstall.Input
import IsotropicDrift.Proofs.RepairConseq.NewGeneration
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.UnitB.Prefix

/-!
# `h_meas_state` from `update_a` and the unit-solution clause (Section 13 (v))

The library `recInst_h_meas_state_of_inputs` takes a long list of measurability inputs.  All of
them but the measurable versions of the unit solution `u_γ`, `∇u_γ` on `W_γ` (Section 13) follow from
the library exports of `RecordsBorelGroups` and `UpdateMeasGeometry`:

* the listing of the admitted groups, their cutoffs `θ_γ` (`rbg_admitted_listing`);
* `dist_n` (`rbg_distN_measurable`), the labels and pending family of the next state
  (`rbg_state_marks_measurable`), the new labels (`RbgStage.listed_newLabels`);
* the balls `𝒲_6`, `𝒲_7` (`rbc_dilated_measurable`) and the local finiteness of the repair
  balls (`rbc_admitted_window_finite`).

The unit-solution clause is quantified over every measurable listing of the admitted groups.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open IsotropicDrift.Proofs.RecordsBorelInstall IsotropicDrift.Proofs.RecordsBorelGroups

namespace IsotropicDrift.Proofs.RecordsBorelClose

variable {d : ℕ}

/-- **`h_meas_state` of `records_measurable_of_inputs` from `update_a` and the unit-solution
clause** (Section 13 (v)).  The clause `h_unit` says: along every measurable listing of the groups
admitted at step `n` (with their repair balls), the unit solution `u_γ` and its gradient have
jointly measurable versions on `W_γ` (Section 13). -/
theorem rbc_h_meas_state_of_update_a_and_unit (hd : 3 ≤ d)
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
    (h_unit : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ (I : Type) (_ : Countable I) (ℓ : I → RealSpace d p.Lam → GroupBall d)
        (S : RealSpace d p.Lam → Set I),
      (∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).center) →
      (∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).radius) →
      (∀ i, MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ] {ω | i ∈ S ω}) →
      (∀ ω, InjOn (fun i => ℓ i ω) (S ω)) →
      (∀ ω : RealSpace d p.Lam, (fun i => ℓ i ω) '' S ω =
        (recInstCtx p kit run ω).admitted n) →
      (∀ i, ∃ U : RealSpace d p.Lam × Vec d → ℝ,
        Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] U ∧
        ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
          ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), U (ω, x) = w.u x) ∧
      (∀ i, ∃ DU : RealSpace d p.Lam × Vec d → Vec d,
        Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] DU ∧
        ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
          ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), DU (ω, x) = w.du x)) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, stateSigma univ]
        (fun ω : RealSpace d p.Lam => run.state (n + 1) ω.1) := by
  have h_upd : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) :=
    h_update_a.mono fun _ _ _ _ _ _ h run n hr hI hu => (h run n hr hI hu).1
  have hpar := forParameters_imp₂ forParameters_lam_le_c0 new_generation
    (R := fun p : ConstructionParams d => _ ∧ _) (fun _ a b => And.intro a b)
  have hpar2 := forParameters_imp₂ (rbc_admitted_window_finite (d := d))
    (forParameters_imp₂ (rbc_dilated_measurable hd) rbc_nextLabels_admissible
      (R := fun p : ConstructionParams d => _ ∧ _) (fun _ a b => And.intro a b))
    (R := fun p : ConstructionParams d => _ ∧ _) (fun _ a b => And.intro a b)
  have hstand : ForConstructionsK (d := d) fun p kit _ _ _ _ =>
      ∃ κ : KitConstants d, KitSpec κ p kit ∧ κ.Standing p := forConstructionsK_standing hd
  have hscales : ForConstructionsK (d := d) fun p _ _ _ _ _ => StepScales p :=
    forConstructionsK_stepScales hd
  have hsw : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ, 8 ≤ n →
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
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
          c.gAll n w x = 1 ∧ c.hAddAll kit n w x = 0 := installation_sweep_input hd
  have hall := ForConstructionsK.and (ForConstructionsK.and
    (ForConstructionsK.and (ForConstructionsK.and hstand h_upd)
      (ForConstructionsK.and (rbg_admitted_listing hd h_upd) (rbg_distN_measurable hd h_upd)))
    (ForConstructionsK.and (rbg_state_marks_measurable hd h_upd)
      (rbg_repair_groups_of_upd_local hd h_upd))) 
    (ForConstructionsK.and (ForConstructionsK.and h_unit hscales)
      (ForConstructionsK.and (forConstructionsK_of_forParameters hpar)
        (ForConstructionsK.and hsw (forConstructionsK_of_forParameters hpar2))))
  refine hall.mono ?_
  rintro p kit Ω _ P X ⟨⟨⟨⟨⟨κ, hk, hp⟩, hupd⟩, hlist, hdistF⟩, hmarks, hgroups⟩, ⟨hunit, hsc⟩,
    ⟨hLam, hnew⟩, hsweep, hfinP, hdilP, hadm⟩ run n hrun hI
  have hd0 : 0 < d := by omega
  let _ : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m (n + 1)) univ
  obtain ⟨γ, S, α, M, κ', K, hS, hγc, hγr, hinj, himg, hθ, -⟩ := hlist run n hrun hI
  have hdist := hdistF run n hrun hI
  obtain ⟨hlab, hpend⟩ := hmarks run n hrun hI
  obtain ⟨H, R, St, -⟩ := hgroups run n hrun hI n le_rfl
  have hRunn : IsRunUpTo p kit P X run n := hrun.restrict (Nat.le_succ n)
  have hupd' := hupd run n hRunn hI fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1
  have hstep : ∀ ω : RealSpace d p.Lam, stepRel p kit (good p kit run) run n ω.1 := fun ω =>
    hrun.step n (Nat.lt_succ_self n) ω.1 ω.2
  have h8 : ∀ (ω : RealSpace d p.Lam) i, i ∈ S ω → 8 ≤ n := by
    intro ω i hi
    have : γ i ω ∈ (recInstCtx p kit run ω).admitted n := by
      rw [← himg ω]
      exact ⟨i, hi, rfl⟩
    have h9 := this.1
    omega
  have hnl : Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, configSigma (Label d)]
      fun ω : RealSpace d p.Lam => (recInstCtx p kit run ω).newLabels n :=
    rbg_measurable_config_of_listed (St.listed_newLabels hd0 H le_rfl)
  have hpe : Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, configSigma (PendingEntry d)]
      fun ω : RealSpace d p.Lam => (recInstCtx p kit run ω).pendingNext n := by
    have he : (fun ω : RealSpace d p.Lam => (run.state (n + 1) ω.1).pending) =
        fun ω => (recInstCtx p kit run ω).pendingNext n := by
      funext ω
      exact (hstep ω).2.2.1
    rw [← he]
    exact hpend
  have hnext : Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, configSigma (Label d)]
      fun ω : RealSpace d p.Lam => (recInstCtx p kit run ω).nextLabels n := by
    have he : (fun ω : RealSpace d p.Lam => (run.state (n + 1) ω.1).labels) =
        fun ω => (recInstCtx p kit run ω).nextLabels n := by
      funext ω
      exact (hstep ω).2.1
    rw [← he]
    exact hlab
  have hadm' : ∀ ω : RealSpace d p.Lam,
      IsAdmissibleHierarchy p.S (n + 1) ((recInstCtx p kit run ω).nextLabels n) := fun ω =>
    hadm (recInstCtx p kit run ω) rfl n ((hI n le_rfl).h2 ω.1 ω.2).1 ((hI n le_rfl).h2 ω.1 ω.2).2
  have hUs := hdilP (RealSpace d p.Lam) n _ hadm' hnext ⟨6, by decide⟩
  have hVs := hdilP (RealSpace d p.Lam) n _ hadm' hnext ⟨7, by decide⟩
  obtain ⟨hU, hDU⟩ := hunit run n hrun hI ℕ inferInstance γ S hγc hγr hS hinj himg
  refine recInst_measurable_state_succ hp hk.2.2.2.2.2.1 hrun (by omega) hLam.1 hupd' γ S hγc hγr
    hS hinj himg ?_ hdist hUs hVs ?_ (fun g => ?_) ?_ hU hDU hsc hI hnl hpe
  · intro ω k
    rcases (windowIdx S (fun i ω => repairBall (γ i ω)) (recInstWindow d k) ω).eq_empty_or_nonempty
      with he | ⟨i0, hi0⟩
    · rw [he]
      exact finite_empty
    · have hH := (hI n le_rfl).h2 ω.1 ω.2
      refine Set.Finite.of_finite_image (f := fun i => γ i ω) ?_ ((hinj ω).mono fun i hi => hi.1)
      refine (hfinP (recInstCtx p kit run ω) rfl n (h8 ω i0 hi0.1) hH.1 hH.2 ((k : ℝ) + 1)).subset ?_
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨?_, hi.2.mono (inter_subset_inter_right _ (rbc_recInstWindow_subset k))⟩
      rw [← himg ω]
      exact ⟨i, hi.1, rfl⟩
  · intro ω i hi
    have hH := (hI n le_rfl).h2 ω.1 ω.2
    have hAdm := (hnew (recInstCtx p kit run ω) rfl n (h8 ω i hi) hH.1 hH.2).1
    exact ⟨h8 ω i hi, (recInstCtx p kit run ω).nextLabels n, hAdm, ⟨7, by decide⟩, by decide,
      ⟨6, by decide⟩, rfl, rfl, rfl⟩
  · obtain ⟨θ, hθm, hθe⟩ := hθ g
    exact ⟨θ, hθm, fun ω hg => Filter.Eventually.of_forall fun x => (hθe ω hg x).symm⟩
  · intro ω i hi w hw
    have hγ : γ i ω ∈ (recInstCtx p kit run ω).admitted n := by
      rw [← himg ω]
      exact ⟨i, hi, rfl⟩
    exact (((hsweep run n (h8 ω i hi) hRunn hI (fun ω' hω' =>
      (hrun.step n (Nat.lt_succ_self n) ω' hω').1) ω.1 ω.2).1 _ hγ).2 w hw).1

end IsotropicDrift.Proofs.RecordsBorelClose

end
