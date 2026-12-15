/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Realization
public import IsotropicDrift.Proofs.UpdateSubstepLocal.RunInputs
public import IsotropicDrift.Proofs.UpdateMaskLocal.Agree
import IsotropicDrift.Proofs.UpdateMaskLocal.Mask
import IsotropicDrift.Proofs.UpdateMaskLocal.Inputs
import IsotropicDrift.Proofs.UpdateCovariance.State
import IsotropicDrift.Proofs.RunUnique.AEEq
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# Locality of the inputs of the update from the run through stage `n` (Section 11)

These are the library `maskAgree_of_agreeBelow`,
`SubLocScales.side_of_run`, `SubLocScales.data_of_agreeBelow`, `subLoc_agreeBelow_of_realAgree` and
`update_subResid_determined`, restated for `IsRunUpTo p kit P X run n` together with the update
relation of step `n` in place of `IsRunUpTo p kit P X run (n + 1)`.  The library proofs read from the
run only the representatives of the states `k ≤ n` and the pending clause of the steps `m < n`;
the step `n` enters through the update relation `updateStepRel` alone.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- Agreement of two realizations of a run on `W^{(R)}` below the update gives `MaskAgree`. -/
theorem maskAgree_of_agreeBelow_upTo {p : ConstructionParams d} (hs : RecLocScales p) {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d}
    {n : ℕ} (hRun : IsRunUpTo p kit P X run n)
    (hInd : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω ω' : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hω' : InRealizationSpace p.Lam ω')
    {W : Set (PDE.Vec d)} (hW : IsOpen W) {R : ℝ}
    (hag : (RepairCtx.ofRun p (good p kit run) run ω).AgreeBelow
      (RepairCtx.ofRun p (good p kit run) run ω') (thicken R W) n) :
    MaskAgree (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run ω') W R n := by
  set V := thicken R W with hV
  have hVopen : IsOpen V := subLoc_isOpen_thicken _ hW
  have hmem (x : PDE.Vec d) (hx : RecNear W R x) : x ∈ V := hx.mem_thicken le_rfl
  have hadm (ω : Realization d) (hω : InRealizationSpace p.Lam ω) (h : ℕ) (hh : h ≤ n) :
      IsAdmissibleHierarchy p.S h (run.state h ω).labels :=
    ((hInd h hh).h2 ω hω).1
  have hrun (ω : Realization d) (hω : InRealizationSpace p.Lam ω) (m : ℕ) (hm : m + 1 ≤ n) :
      (run.state (m + 1) ω).pending =
        (RepairCtx.ofRun p (good p kit run) run ω).pendingNext m :=
    (hRun.step m (by omega) ω hω).2.2.1
  refine
    { p := rfl
      scales := hs
      labels := fun h hh β hβ => ?_
      pending := fun h hh e he => ?_
      good := fun h hh y hy => (hag.1 h hh).2.2.2 y (hmem _ hy)
      rho := fun h hh x hx => ?_
      adm := hadm ω hω
      adm' := hadm ω' hω'
      count := ((hInd n le_rfl).h2 ω hω).2
      count' := ((hInd n le_rfl).h2 ω' hω').2
      run := hrun ω hω
      run' := hrun ω' hω' }
  · have hl : labelsMeeting V (run.state h ω).labels =
        labelsMeeting V (run.state h ω').labels := (hag.1 h hh).2.1
    have hmeet (H : Set (Label d)) (hH : IsAdmissibleHierarchy p.S h H) (hβH : β ∈ H) :
        β ∈ labelsMeeting V H := by
      refine ⟨hβH, β.center, ?_, hmem _ hβ⟩
      change PDE.vecEuclideanNorm (β.center - β.center) < β.radius
      rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact (hH.1.1 β hβH).1
    constructor
    · intro hb
      have h' := hl ▸ hmeet _ (hadm ω hω h hh) hb
      exact h'.1
    · intro hb
      have h' := hl.symm ▸ hmeet _ (hadm ω' hω' h hh) hb
      exact h'.1
  · have hl : pendingMeeting V (run.state h ω).pending =
        pendingMeeting V (run.state h ω').pending := (hag.1 h hh).2.2.1
    obtain ⟨x, hx, hxn⟩ := he
    have hne : (eBall e.baseCenter e.baseRadius ∩ V).Nonempty := ⟨x, hx, hmem _ hxn⟩
    constructor
    · intro hp
      have h' : e ∈ pendingMeeting V (run.state h ω).pending := ⟨hp, hne⟩
      rw [hl] at h'
      exact h'.1
    · intro hp
      have h' : e ∈ pendingMeeting V (run.state h ω').pending := ⟨hp, hne⟩
      rw [← hl] at h'
      exact h'.1
  · have hae : (fun x => (run.state h ω).fields.rho x) =ᵐ[volume.restrict V]
        fun x => (run.state h ω').fields.rho x :=
      (hag.1 h hh).1.mono fun x hx => hx.1
    exact Measure.eqOn_open_of_ae_eq hae hVopen
      (hRun.state_representative h (by omega) ω).1.continuousOn
      (hRun.state_representative h (by omega) ω').1.continuousOn (hmem x hx)


/-- **`AgreeBelow` from agreement of the realizations** (H1): two realizations which agree a.e.
on `V^{(30 r_n)}` through level `m_n` have histories which agree on the open bounded set `V`
below the update of step `n`. -/
theorem subLoc_agreeBelow_of_realAgree_upTo {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P X run n)
    (hInd : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω ω' : RealSpace d p.Lam}
    {V : Set (Vec d)} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hm : ∀ k ≤ n, p.S.m k ≤ p.S.m n) (hr : ∀ k ≤ n, p.S.r k ≤ p.S.r n)
    (hr0 : ∀ k, 0 < p.S.r k)
    (h : SubLocRealAgree (p.S.m n) (thicken (30 * p.S.r n) V) ω.1 ω'.1) :
    (RepairCtx.ofRun p (good p kit run) run ω.1).AgreeBelow
      (RepairCtx.ofRun p (good p kit run) run ω'.1) V n := by
  have hVsub : V ⊆ thicken (30 * p.S.r n) V := subLoc_subset_thicken _ _
  refine ⟨fun k hk => ?_, ae_restrict_of_ae_restrict_of_subset hVsub h.1,
    fun m hm' => ae_restrict_of_ae_restrict_of_subset hVsub (h.2 m hm')⟩
  have hrk := hr k hk
  have hrk0 := hr0 k
  have hI := hInd k hk
  have h12 : SubLocRealAgree (p.S.m k) (thicken (12 * p.S.r k) V) ω.1 ω'.1 :=
    h.mono (subLoc_thicken_mono (by linarith only [hrk, hrk0]) Subset.rfl) (hm k hk)
  obtain ⟨hs1, hs2, hs3⟩ := subLoc_state_agree hI.h1_state.1 hV hVb h12
    (hRun.state_representative k hk ω.1)
    (hRun.state_representative k hk ω'.1)
  refine ⟨hs1, hs2, hs3, fun y hy => ?_⟩
  refine subLoc_events_agree hI.h1_events.1 (h.mono ?_ (hm k hk))
  exact (subLoc_cube_subset_thicken (by positivity) hy).trans
    (subLoc_thicken_mono (by linarith only [hrk, hrk0]) Subset.rfl)


variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → Realization d} {run : Run d} {n : ℕ}

namespace SubLocScales

include F

/-- The update data of a realization of a run satisfy the standing facts. -/
theorem side_of_run_upTo (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hRun : IsRunUpTo p kit P X run n)
    (hInd : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) {dat : UpdateData d}
    (hdat : IsUpdateData p kit dat n (run.sigma n)
      ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω) :
    SubLocSide p kit n (run.sigma n) ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
      (run.state n ω) ω dat := by
  have hI := hInd n le_rfl
  have hH := (hI.h2 ω hω).1
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hI.h3 ω hω
  have hopen : IsOpen ((RepairCtx.ofRun p (good p kit run) run ω).mask n) :=
    UpdateCovariance.updCov_isOpen_mask _ n fun D hD =>
      ((F.geom n _ hH).hole D hD).1
  exact
    { adm := hH
      real := hω
      lam := hΛ1
      lam_le := hΛ
      sigma := hI.h3_sigma
      mask := hopen.measurableSet
      rep := hRun.state_representative n le_rfl ω
      pos := hρ
      skew := hskew
      off := hH3
      data := hdat }

/-- **The inputs of the update are local** (Section 11): agreement of the stage data on the
`1300 √d N_{n+8} r_n`-neighbourhood of the open set `W` below the update gives agreement of the
inputs of the update on `W`, and of `h_n`, `a`, `b_{m_n}` there. -/
theorem data_of_agreeBelow_upTo (hRun : IsRunUpTo p kit P X run n)
    (hInd : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω ω' : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hω' : InRealizationSpace p.Lam ω')
    {W : Set (Vec d)} (hW : IsOpen W)
    (hag : (RepairCtx.ofRun p (good p kit run) run ω).AgreeBelow
      (RepairCtx.ofRun p (good p kit run) run ω') (thicken (subLocMaskReach p n) W) n) :
    SubLocData p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
        ((RepairCtx.ofRun p (good p kit run) run ω').mask n) (run.state n ω)
        (run.state n ω') ω ω' W ∧
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W →
        (run.state n ω).fields.h x = (run.state n ω').fields.h x) ∧
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W → ω.a x = ω'.a x) ∧
      ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W → ω.b (p.S.m n) x = ω'.b (p.S.m n) x := by
  have A : MaskAgree (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run ω') W (subLocMaskReach p n) n :=
    maskAgree_of_agreeBelow_upTo F.base hRun hInd hω hω' hW hag
  have hu := A.maskUnit_pos (n := n)
  have hR : 1300 * (RepairCtx.ofRun p (good p kit run) run ω).maskUnit n ≤
      subLocMaskReach p n := by
    refine le_of_eq ?_
    change 1300 * (Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n) = subLocMaskReach p n
    unfold subLocMaskReach
    ring
  set V := thicken (subLocMaskReach p n) W with hV
  have hVo : IsOpen V := subLoc_isOpen_thicken _ hW
  have hWV : W ⊆ V := subLoc_subset_thicken _ _
  obtain ⟨hae, hlab, -, -⟩ := hag.1 n le_rfl
  have toW {Q : Vec d → Prop} (h : ∀ᵐ x ∂(volume.restrict V), Q x) :
      ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W → Q x := by
    filter_upwards [(ae_restrict_iff' hVo.measurableSet).mp h] with x hx hxW
    exact hx (hWV hxW)
  have hfields : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W →
      (run.state n ω).fields.rho x = (run.state n ω').fields.rho x ∧
      (run.state n ω).fields.drho x = (run.state n ω').fields.drho x ∧
      (run.state n ω).fields.h x = (run.state n ω').fields.h x ∧
      ∀ i j, (run.state n ω).fields.dh i j x = (run.state n ω').fields.dh i j x := toW hae
  have ha : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W → ω.a x = ω'.a x := toW hag.2.1
  have hb : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W →
      ω.b (p.S.m n) x = ω'.b (p.S.m n) x := toW (hag.2.2 (p.S.m n) le_rfl)
  refine ⟨?_, hfields.mono fun x hx h => (hx h).2.2.1, ha, hb⟩
  have hmask := A.mask_inter_eq (by linarith only [hR, hu])
  refine
    { labels := fun β hβ => ?_
      mask := fun x hx => ?_
      holeU := fun x hx => A.mem_holeUnion_iff (by linarith only [hR, hu]) hx
      rho := fun x hx => ?_
      coeff := ?_
      resid := ?_ }
  · have hmem (s : State d) (hs : IsAdmissibleHierarchy p.S n s.labels) (h : β ∈ s.labels) :
        β ∈ labelsMeeting V s.labels :=
      ⟨h, β.center, subLoc_mem_eBall_self _ (F.label_radius_pos hs h), hWV hβ⟩
    have e : labelsMeeting V (run.state n ω).labels =
        labelsMeeting V (run.state n ω').labels := hlab
    constructor
    · intro h
      have hm := hmem _ ((hInd n le_rfl).h2 ω hω).1 h
      rw [e] at hm
      exact hm.1
    · intro h
      have hm := hmem _ ((hInd n le_rfl).h2 ω' hω').1 h
      rw [← e] at hm
      exact hm.1
  · constructor
    · intro h
      have : x ∈ (RepairCtx.ofRun p (good p kit run) run ω).mask n ∩ W := ⟨h, hx⟩
      rw [hmask] at this
      exact this.1
    · intro h
      have : x ∈ (RepairCtx.ofRun p (good p kit run) run ω').mask n ∩ W := ⟨h, hx⟩
      rw [← hmask] at this
      exact this.1
  · have h : (fun x => (run.state n ω).fields.rho x) =ᵐ[volume.restrict V]
        fun x => (run.state n ω').fields.rho x := hae.mono fun x hx => hx.1
    exact Measure.eqOn_open_of_ae_eq h hVo
      (hRun.state_representative n le_rfl ω).1.continuousOn
      (hRun.state_representative n le_rfl ω').1.continuousOn (hWV hx)
  · filter_upwards [hfields, ha] with x h1 h2 hx
    unfold State.coeff gaugedCoeff
    rw [h2 hx, (h1 hx).1, (h1 hx).2.2.1]
  · filter_upwards [hfields, ha, hb] with x h1 h2 h3 hx
    obtain ⟨e1, e2, -, e4⟩ := h1 hx
    unfold State.residual gaugedDrift
    simp only [h2 hx, h3 hx, e1, e2, e4]


end SubLocScales

theorem subLoc_scale_mono_upTo (p : ConstructionParams d) :
    (∀ n, ∀ k ≤ n, p.S.m k ≤ p.S.m n) ∧ (∀ n, ∀ k ≤ n, p.S.r k ≤ p.S.r n) ∧
      ∀ k, 0 < p.S.r k := by
  have hr (n k : ℕ) (hk : k ≤ n) : p.S.r k ≤ p.S.r n := hierarchy_radius_mono p.S hk
  refine ⟨fun n k hk => ?_, hr, fun k => hierarchy_radius_pos p.S k⟩
  have h := hr n k hk
  unfold ScaleParameters.r at h
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp h

/-- **`f_ν` is determined by `ω_{m_n}`** (Section 11), from the run through stage `n` and the
update relation of step `n`. -/
theorem update_subResid_determined_upTo (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U → ∀ ν ≤ nSub d,
      ∀ ω ω' : RealSpace d p.Lam,
        SubLocRealAgree (p.S.m n) (thicken (subLocReach p n ν +
          1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n + 30 * p.S.r n) U)
          ω.1 ω'.1 →
        ∀ᵐ x ∂(volume.restrict U), run.subResid n ω.1 ν x = run.subResid n ω'.1 ν x := by
  refine (forConstructionsK_subLocScales hd).mono ?_
  rintro p kit Ω _ P X ⟨hΛ1, hΛ, κ, F⟩ run n hRun hInd hupd U hU hUb ν hν ω ω' hag
  obtain ⟨hm, hr, hr0⟩ := subLoc_scale_mono_upTo p
  set R := subLocReach p n ν +
    1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n with hR
  have hR0 : 0 ≤ R := by
    have h1 := subLocReach_nonneg p n ν
    have h2 := subLocMaskReach_nonneg p n
    unfold subLocMaskReach at h2
    linarith only [hR, h1, h2]
  have h30 : 0 ≤ 30 * p.S.r n := mul_nonneg (by norm_num) (hr0 n).le
  have hV := subLoc_isOpen_thicken R hU
  have hAB := subLoc_agreeBelow_of_realAgree_upTo hRun hInd (ω := ω) (ω' := ω') hV
    (subLoc_isBounded_thicken R hUb) (hm n) (hr n) hr0
    (hag.mono ((subLoc_thicken_thicken h30 hR0 U).trans
      (subLoc_thicken_mono (add_comm _ _).le Subset.rfl)) le_rfl)
  obtain ⟨-, dat, hdat, hf, -⟩ := hupd ω.1 ω.2
  obtain ⟨-, dat', hdat', hf', -⟩ := hupd ω'.1 ω'.2
  set W := thicken (subLocReach p n ν) U with hW
  have hWo : IsOpen W := subLoc_isOpen_thicken _ hU
  have hagW : (RepairCtx.ofRun p (good p kit run) run ω.1).AgreeBelow
      (RepairCtx.ofRun p (good p kit run) run ω'.1) (thicken (subLocMaskReach p n) W) n := by
    refine hAB.mono ((subLoc_thicken_thicken (subLocMaskReach_nonneg p n)
      (subLocReach_nonneg p n ν) U).trans (subLoc_thicken_mono ?_ Subset.rfl))
    rw [add_comm]
    exact le_rfl
  have hdata := (F.data_of_agreeBelow_upTo hRun hInd ω.2 ω'.2 hWo hagW).1
  have h := F.fNu_local (F.side_of_run_upTo hΛ1 hΛ hRun hInd ω.2 hdat)
    (F.side_of_run_upTo hΛ1 hΛ hRun hInd ω'.2 hdat') ν hν U hdata
  refine (ae_restrict_iff' hU.measurableSet).mpr ?_
  filter_upwards [h, hf ν hν, hf' ν hν] with x h1 h2 h3 hx
  rw [h2, h3]
  exact h1 hx

end IsotropicDrift.Construction

end
