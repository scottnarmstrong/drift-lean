/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Proofs.RunUnique.AEEq
import IsotropicDrift.Construction.Representative
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.Merge.Repair

/-!
# Carrying an installation across updates with equal values (Section 13)

Two histories whose stage-`n` states and updated pairs have equal values, and weak gradients
equal a.e., have a.e. equal currents `𝐉_γ`. The sweep operator of the kit is specified only
on admissible inputs, so for `n ≥ 8` an installation is carried across under the hypotheses
that the currents are admissible inputs of p.sweep (Section 13). Before output stage nine
there is nothing to sweep.

The congruence of the canonical active union repeats the private lemma of
`Proofs/Unit/InstallCongr`.
-/

public section

open PDE MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem admitted_eq_empty_of_lt (c : RepairCtx d) {n : ℕ} (hn : n < 8) :
    c.admitted n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro γ hγ
  change 9 ≤ n + 1 ∧ _ at hγ
  omega

/-- Before output stage nine an installation does not see which representative of the
updated pair was used (Section 13). -/
theorem RepairCtx.installRel_of_aeEq_of_lt_eight (c c' : RepairCtx d) (kit : Kit d) {n : ℕ}
    (hn : n < 8) (hu : (c.upd n).AEEq (c'.upd n)) {next : FieldPair d}
    (h : c'.InstallRel kit n next) : c.InstallRel kit n next := by
  obtain ⟨hrep, w, -, hρ, hh⟩ := h
  have he := admitted_eq_empty_of_lt c hn
  have he' := admitted_eq_empty_of_lt c' hn
  refine ⟨hrep, w, ?_, ?_, ?_⟩
  · simp only [he, mem_empty_iff_false, false_implies, implies_true]
  · refine hρ.trans (Eventually.of_forall fun x => ?_)
    simp only [RepairCtx.gAll, he, he', finprod_mem_empty, hu.rho]
  · refine hh.trans (Eventually.of_forall fun x => ?_)
    simp only [RepairCtx.gAll, RepairCtx.hAddAll, he, he', finprod_mem_empty,
      finsum_mem_empty, hu.h]

/-- Before output stage nine the installation is determined by the updated pair
(Section 13). -/
theorem RepairCtx.installRel_aeEq_of_lt_eight (c : RepairCtx d) (kit : Kit d) {n : ℕ}
    (hd : 3 ≤ d) (hn : n < 8) {next next' : FieldPair d}
    (h : c.InstallRel kit n next) (h' : c.InstallRel kit n next') : next.AEEq next' := by
  obtain ⟨hrep, w, -, hρ, hh⟩ := h
  obtain ⟨hrep', w', -, hρ', hh'⟩ := h'
  have he := admitted_eq_empty_of_lt c hn
  have heq : next.rho =ᵐ[volume] next'.rho ∧ next.h =ᵐ[volume] next'.h := by
    constructor
    · refine hρ.trans (EventuallyEq.trans (Eventually.of_forall fun x => ?_) hρ'.symm)
      simp only [RepairCtx.gAll, he, finprod_mem_empty]
    · refine hh.trans (EventuallyEq.trans (Eventually.of_forall fun x => ?_) hh'.symm)
      simp only [RepairCtx.gAll, RepairCtx.hAddAll, he, finprod_mem_empty, finsum_mem_empty]
  obtain ⟨h1, h2, h3, h4⟩ := hrep.eq_of_ae_eq hrep' hd heq.1 heq.2
  exact ⟨h1, h2, h3, h4⟩

private theorem activeUnion_inward_congr {Us Vs : Set (Label d)} {z : Vec d} {R R' : ℝ}
    {J J' : Vec d → Vec d}
    (hcomponent : ∀ x ∈ ballsSet Vs ∩ closure (eBall z R),
      connectedComponentIn (ballsSet Vs) x ⊆ eBall z R')
    (hJ : J =ᵐ[volume.restrict (eBall z R')] J') :
    activeUnion Us Vs z R (.inward R') J = activeUnion Us Vs z R (.inward R') J' := by
  let V := ballsSet (sweepRelevantBalls z R (.inward R') Vs)
  have hsub : V ⊆ ballsSet Vs := by
    intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨β, hβ.1, hxβ⟩
  have heq (x : Vec d) (hx : x ∈ V ∩ closure (eBall z R)) :
      (∫⁻ y in ballsSet Us ∩ connectedComponentIn V x,
        ENNReal.ofReal (vecEuclideanNorm (J y)) ^ (2 * d)) =
      ∫⁻ y in ballsSet Us ∩ connectedComponentIn V x,
        ENNReal.ofReal (vecEuclideanNorm (J' y)) ^ (2 * d) := by
    have hc := (connectedComponentIn_mono x hsub).trans (hcomponent x ⟨hsub hx.1, hx.2⟩)
    apply lintegral_congr_ae
    have hj : J =ᵐ[volume.restrict (ballsSet Us ∩ connectedComponentIn V x)] J' :=
      ae_mono (Measure.restrict_mono_set volume (inter_subset_right.trans hc)) hJ
    exact hj.mono fun _ hy => congrArg (fun v => ENNReal.ofReal (vecEuclideanNorm v) ^ (2 * d)) hy
  have hactive : {x ∈ V ∩ closure (eBall z R) | 0 < ∫⁻ y in ballsSet Us ∩
      connectedComponentIn V x, ENNReal.ofReal (vecEuclideanNorm (J y)) ^ (2 * d)} =
      {x ∈ V ∩ closure (eBall z R) | 0 < ∫⁻ y in ballsSet Us ∩
      connectedComponentIn V x, ENNReal.ofReal (vecEuclideanNorm (J' y)) ^ (2 * d)} := by
    ext x
    change (_ ∧ _) ↔ (_ ∧ _)
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, heq x hx ▸ h⟩, fun ⟨hx, h⟩ => ⟨hx, (heq x hx).symm ▸ h⟩⟩
  change (⋃ x ∈ _, connectedComponentIn V x) = ⋃ x ∈ _, connectedComponentIn V x
  rw [hactive]

/-- An installation for the history `c'` is an installation for a history `c` with the same
values and a.e. the same weak gradients at stage `n`, when every current of `c` is an
admissible input of the inward sweep (Section 13). -/
theorem RepairCtx.installRel_of_aeEq (c c' : RepairCtx d) (kit : Kit d) (n : ℕ)
    (hp : c.p = c'.p) (hω : c.ω = c'.ω) (hst : (c.st n).AEEq (c'.st n))
    (hu : (c.upd n).AEEq (c'.upd n)) (hadm : c.admitted n = c'.admitted n)
    {κ : KitConstants d} (hstand : κ.Standing c.p)
    (hkit : SweepSpec κ c.p kit.sweepQ kit.sweepTheta)
    (hpair : IsIncreasingPairBalls c.p n
      (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩))
    (hinput : ∀ γ ∈ c.admitted n, ∀ w, c.IsWitness n γ w →
      let Us := dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩
      let Vs := dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩
      let dom := SweepDomain.inward (1.8 * γ.radius)
      SweepInput Us Vs γ.center (1.50 * γ.radius) dom
        (activeUnion Us Vs γ.center (1.50 * γ.radius) dom (c.current n γ w)) (c.current n γ w))
    {next : FieldPair d} (h : c'.InstallRel kit n next) : c.InstallRel kit n next := by
  classical
  obtain ⟨hrep, w, hw', hρ, hh⟩ := h
  have hlabels : c.newLabels n = c'.newLabels n := by
    simp only [RepairCtx.newLabels, hadm]
  have hnext : c.nextLabels n = c'.nextLabels n := by
    simp only [RepairCtx.nextLabels, hst.labels, hlabels]
  have hzeta (γ : GroupBall d) : c.zeta n γ = c'.zeta n γ := by
    funext x
    simp only [RepairCtx.zeta, hp, hst.labels]
  have htheta (γ : GroupBall d) : c.theta n γ = c'.theta n γ := by
    funext x
    simp only [RepairCtx.theta, RepairCtx.phi, hp, hst.labels]
  have haNew : c.aNew n = c'.aNew n := by
    simp only [RepairCtx.aNew, hω, hu.rho, hu.h]
  have heNew : c.eNew n =ᵐ[volume] c'.eNew n := by
    unfold RepairCtx.eNew
    rw [hp, hω]
    exact hu.residual c'.ω _
  have hcur (γ : GroupBall d) (v : InstallWitness d) :
      c.current n γ v =ᵐ[volume] c'.current n γ v := by
    filter_upwards [heNew] with x hx
    simp only [RepairCtx.current, haNew, htheta, hx]
  have hw (γ : GroupBall d) (hγ : γ ∈ c.admitted n) : c.IsWitness n γ (w γ) := by
    obtain ⟨⟨htrace, heq⟩, hcont, hsob, hz⟩ := hw' γ (hadm ▸ hγ)
    refine ⟨⟨htrace, fun φ => ?_⟩, hcont, hsob, (hzeta γ).symm ▸ hz⟩
    have hflux : (fun x => PDE.vecDot
          (PDE.matVecMul (c.aNew n x).transpose ((w γ).du x) +
            ((w γ).u x * c.theta n γ x) • c.eNew n x) (fun i => φ.partialDeriv i x))
        =ᵐ[volume.restrict (repairBall γ)] fun x => PDE.vecDot
          (PDE.matVecMul (c'.aNew n x).transpose ((w γ).du x) +
            ((w γ).u x * c'.theta n γ x) • c'.eNew n x) (fun i => φ.partialDeriv i x) :=
      (ae_restrict_of_ae heNew).mono fun x hx => by simp only [haNew, htheta, hx]
    exact ⟨(heq φ).1.congr hflux.symm, (integral_congr_ae hflux).trans (heq φ).2⟩
  have hcorrection (γ : c.admitted n) :
      c.haddGroup kit n γ (w γ) =ᵐ[volume] c'.haddGroup kit n γ (w γ) := by
    have hS := hinput γ γ.2 (w γ) (hw γ γ.2)
    let Us := dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩
    let Vs := dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩
    let z := (γ : GroupBall d).center
    let R := 1.50 * (γ : GroupBall d).radius
    let dom := SweepDomain.inward (1.8 * (γ : GroupBall d).radius)
    let J := c.current n γ (w γ)
    let J' := c'.current n γ (w γ)
    let VA := activeUnion Us Vs z R dom J
    have hJ : J =ᵐ[volume.restrict (eBall z (1.8 * (γ : GroupBall d).radius))] J' :=
      ae_restrict_of_ae (hcur γ (w γ))
    have he : VA = activeUnion Us Vs z R dom J' := activeUnion_inward_congr hS.1.2.2.2.2 hJ
    have hlocal := ((hkit hstand n).1 Us Vs hpair z R dom VA).2.2.1
      Us Vs hpair rfl rfl J J' hS hJ
    have hP : c.pGroup kit n γ (w γ) =ᵐ[volume.restrict (eBall z R)]
        c'.pGroup kit n γ (w γ) := by
      have hP' : c'.pGroup kit n γ (w γ) = kit.sweepTheta n Us Vs z R dom
          (activeUnion Us Vs z R dom J') J' := by
        simp only [RepairCtx.pGroup, ← hp, ← hnext]
        rfl
      rw [hP', ← he]
      exact hlocal.2
    filter_upwards [(ae_restrict_iff' (isOpen_eBall _ _).measurableSet).mp hP] with x hx
    unfold RepairCtx.haddGroup
    rw [← hzeta]
    split_ifs with h
    · rw [hx h]
    · rfl
  have hdis : (c.admitted n).PairwiseDisjoint repairBall := by
    intro γ hγ γ' hγ' hne
    exact c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n hγ.2.1 hγ'.2.1 hne
  have hcount := hdis.countable_of_isOpen
    (fun γ _ => isOpen_eBall γ.center (2 * γ.radius)) (fun γ hγ => by
      have hS := hinput γ hγ (w γ) (hw γ hγ)
      have h := hS.1.1
      refine ⟨γ.center, ?_⟩
      change vecEuclideanNorm (γ.center - γ.center) < 2 * γ.radius
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      linarith only [h])
  let : Countable (c.admitted n) := hcount.to_subtype
  have hsum : c.hAddAll kit n w =ᵐ[volume] c'.hAddAll kit n w := by
    filter_upwards [ae_all_iff.mpr hcorrection] with x hx
    unfold RepairCtx.hAddAll
    rw [← hadm, ← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem]
    exact congrArg finsum (funext hx)
  have hfactor (x : PDE.Vec d) : c.gAll n w x = c'.gAll n w x := by
    simp only [RepairCtx.gAll, RepairCtx.gGroup, hadm, hzeta]
  refine ⟨hrep, w, hw, ?_, ?_⟩
  · exact hρ.trans (Eventually.of_forall fun x => by simp only [hfactor, hu.rho])
  · refine hh.trans ?_
    filter_upwards [hsum] with x hx
    rw [hfactor x, hx, hu.h]

end IsotropicDrift.Construction

end
