/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelInstall.Main
public import IsotropicDrift.Proofs.RecordsBorelInstall.Members
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.InductionStep.Scales
import IsotropicDrift.Proofs.SweepInstall.Input
import IsotropicDrift.Proofs.RepairConseq.NewGeneration
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.UnitB.Prefix

/-!
# `h_meas_state` of `records_measurable_of_inputs` from the installation inputs (Section 13 (v))

**Claim.** For a run through stage `n + 1`, `ω ↦ run.state (n + 1) ω.1` is measurable from
`F_{m_{n+1}}(ℝ^d)` to `stateSigma univ` (the hypothesis `h_meas_state` of the library
`records_measurable_of_inputs`, `Proofs/RecordsMeasurable/Main.lean`).

**Route** (the construction is followed with the toolkit `Foundations/MeasFields`; the Souslin
route of `UpdateMeasurable/AnalyticGraph` would need the whole admission relation and the
witnesses as a Borel relation on a Polish data space, and `RealSpace` with `F_m` is not one).
The state is `(ρ_{n+1}, h_{n+1}, ℋ_{n+1}, 𝒫_{n+1})`:

* `ℋ_{n+1} = ℋ_n ∪ 𝒩` (disjoint, generation `n + 1`): `ℋ_n` is a measurable configuration
  (library `measurable_labels_configSigma`), `𝒩` by `measurable_newLabels_of_listing`;
* `𝒫_{n+1}`: explicit hypothesis;
* `(ρ_{n+1}, h_{n+1}) = (g_all ρ', g_all h' + h^add_all)` a.e. (`d.install`, `InstallRel`), so the
  local integrals are integrals of jointly measurable versions (`NextFields.lean`):
  `g_all = ∏_γ g_γ` (`GAll.lean`) and `h^add_all = ∑_γ ζ_γ 𝐏_γ 1_{B_{1.50R}}` (`HAddAll.lean`) are
  locally finite random products and sums over the listing of the admitted groups
  (`LocalFinite.lean`, `Windows.lean`); `ζ_γ` from `dist_n`; `θ_γ` from the members
  (`Members.lean`); `𝐏_γ = kit.sweepTheta` of the current `𝐉_γ = (a'_t)ᵀ∇u + u θ e'_t`, whose
  jointly measurable representative is built from `a`, `b_m`, `(ρ', h')` (`UpdFields.lean`,
  `CurrentVersion.lean`) and the unit solution; the Borel clause `p.sweep`(iv) along the measurable
  data (`SweepBorel.lean`), the version of an output known only on a random ball
  (`RandomOpen.lean`, `SweepVersion.lean`), and the a.e. invariance of the sweep input and output
  under the class of `𝐉_γ` on `B_{1.8R}` (`SweepInputCongr.lean`, `PGroupCongr.lean`,
  `PGroupVersion.lean`).

**Explicit inputs** (`h_inputs`): measurable listing of the admitted groups and of their members
(centres, radii, memberships, injectivity, local finiteness, image `= admitted`, `= ancestry`; the
new labels listed injectively) and of the pending family; joint measurability
of `dist_n` and measurability of `𝒲_6`, `𝒲_7` for `ballsSigma`; measurable
versions of the unit solution `u_γ`, `∇u_γ` on `W_γ` (Section 13: the solves of `l.unit` for random
data on the random ball `B_{2R}(x_γ)`; the fixed-ball solve is `hasMeasVersion_adjointSol`, the
affine pull-back of `IsUnitSolution` to the unit ball is a hypothesis).  The kit
(`KitSpec`), the scales, the sweep inputs (`installation_sweep_input`) and `𝒲_6 ⊂ 𝒲_7`
(`new_generation`) are discharged from library results.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields

namespace IsotropicDrift.Proofs.RecordsBorelInstall

variable {d : ℕ}

/-- **`h_meas_state` of `records_measurable_of_inputs` from the installation inputs** (Section 13 (v)).
`h_update_local` is the first conjunct of `p.update`(a); `h_inputs` lists the measurability inputs
of the installation (the groups admitted at step `n` and their repair balls as a measurable
listing, the new labels and the pending family as measurable configurations, `dist_n`, the dilated
balls `𝒲_6`, `𝒲_7`, the cutoffs `θ_γ` and the unit solutions `u_γ`). -/
theorem recInst_h_meas_state_of_inputs (hd : 3 ≤ d)
    (h_update_local : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n))
    (h_inputs : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∃ (I : Type) (_ : Countable I) (ℓ : I → RealSpace d p.Lam → GroupBall d)
        (S : RealSpace d p.Lam → Set I),
      (∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).center) ∧
      (∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).radius) ∧
      (∀ i, MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ] {ω | i ∈ S ω}) ∧
      (∀ ω, InjOn (fun i => ℓ i ω) (S ω)) ∧
      (∀ ω : RealSpace d p.Lam, (fun i => ℓ i ω) '' S ω =
        (recInstCtx p kit run ω).admitted n) ∧
      (∀ (ω : RealSpace d p.Lam) k,
        (windowIdx S (fun i ω => repairBall (ℓ i ω)) (recInstWindow d k) ω).Finite) ∧
      Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] (fun q :
        RealSpace d p.Lam × Vec d × Vec d => distN p (run.state n q.1.1).labels q.2.1 q.2.2) ∧
      Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, ballsSigma] (fun ω =>
        dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨6, by decide⟩) ∧
      Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, ballsSigma] (fun ω =>
        dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨7, by decide⟩) ∧
      (∀ i, ∃ U : RealSpace d p.Lam × Vec d → ℝ,
        Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] U ∧
        ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
          ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), U (ω, x) = w.u x) ∧
      (∀ i, ∃ DU : RealSpace d p.Lam × Vec d → Vec d,
        Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] DU ∧
        ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
          ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), DU (ω, x) = w.du x) ∧
      (∃ (J : Type) (_ : Countable J) (cand : I → J → RealSpace d p.Lam → CandBall d)
        (T : I → RealSpace d p.Lam → Set J),
        (∀ i j, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (cand i j ω).center) ∧
        (∀ i j, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (cand i j ω).radius) ∧
        (∀ i j, MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ] {ω | j ∈ T i ω}) ∧
        (∀ i ω, (T i ω).Finite) ∧
        (∀ (ω : RealSpace d p.Lam) i, i ∈ S ω → InjOn (fun j => cand i j ω) (T i ω)) ∧
        (∀ (ω : RealSpace d p.Lam) i, i ∈ S ω →
          (fun j => cand i j ω) '' T i ω = (ℓ i ω).ancestry) ∧
        (∀ ω : RealSpace d p.Lam, InjOn (fun k : I × J =>
          (⟨(cand k.1 k.2 ω).center, (cand k.1 k.2 ω).radius, n + 1⟩ : Label d))
          {k | k.1 ∈ S ω ∧ k.2 ∈ T k.1 ω})) ∧
      Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, configSigma (PendingEntry d)]
        (fun ω : RealSpace d p.Lam => (recInstCtx p kit run ω).pendingNext n)) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, stateSigma univ]
        (fun ω : RealSpace d p.Lam => run.state (n + 1) ω.1) := by
  have hpar := forParameters_imp₂ forParameters_lam_le_c0 new_generation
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
    (ForConstructionsK.and hstand h_update_local) h_inputs)
    (ForConstructionsK.and hscales
      (ForConstructionsK.and (forConstructionsK_of_forParameters hpar) hsw))
  refine hall.mono ?_
  rintro p kit Ω _ P X ⟨⟨⟨⟨κ, hk, hp⟩, hupd⟩, hinp⟩, hsc, ⟨hLam, hnew⟩, hsweep⟩ run n hrun hI
  obtain ⟨I, hI', ℓ, S, hℓc, hℓr, hS, hinj, himg, hfin, hdist, hUs, hVs, hU, hDU, ⟨J, hJc, cand, T, hcc, hcr, hT, hfinT, hinjT, himgT, hlabinj⟩, hpe⟩ :=
    hinp run n hrun hI
  let _ : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m (n + 1)) univ
  have hθ := fun i => exists_measurable_theta n (recInstCtx p kit run) ℓ S i (cand i) (T i)
    (hcc i) (hcr i) (hT i) (hfinT i) (fun ω hi => hinjT ω i hi) (fun ω hi => himgT ω i hi) hdist
  have hnl := measurable_newLabels_of_listing n (recInstCtx p kit run) ℓ S cand T hcc hcr hS hT
    himg (fun ω i hi => himgT ω i hi) hlabinj
  have hRunn : IsRunUpTo p kit P X run n := hrun.restrict (Nat.le_succ n)
  have hupd' := hupd run n hRunn hI fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1
  have h8 : ∀ (ω : RealSpace d p.Lam) i, i ∈ S ω → 8 ≤ n := by
    intro ω i hi
    have : ℓ i ω ∈ (recInstCtx p kit run ω).admitted n := by
      rw [← himg ω]
      exact ⟨i, hi, rfl⟩
    have h9 := this.1
    omega
  refine recInst_measurable_state_succ hp hk.2.2.2.2.2.1 hrun (by omega) hLam.1 hupd' ℓ S hℓc hℓr
    hS hinj himg hfin hdist hUs hVs ?_ hθ ?_ hU hDU hsc hI hnl hpe
  · intro ω i hi
    have hH := (hI n le_rfl).h2 ω.1 ω.2
    have hAdm := (hnew (recInstCtx p kit run ω) rfl n (h8 ω i hi) hH.1 hH.2).1
    exact ⟨h8 ω i hi, (recInstCtx p kit run ω).nextLabels n, hAdm, ⟨7, by decide⟩, by decide,
      ⟨6, by decide⟩, rfl, rfl, rfl⟩
  · intro ω i hi w hw
    have hγ : ℓ i ω ∈ (recInstCtx p kit run ω).admitted n := by
      rw [← himg ω]
      exact ⟨i, hi, rfl⟩
    exact (((hsweep run n (h8 ω i hi) hRunn hI (fun ω' hω' =>
      (hrun.step n (Nat.lt_succ_self n) ω' hω').1) ω.1 ω.2).1 _ hγ).2 w hw).1

end IsotropicDrift.Proofs.RecordsBorelInstall

end
