/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Data
public import IsotropicDrift.Proofs.UpdateMaskLocal.Agree
public import IsotropicDrift.Proofs.UpdateSubstepLocal.Induction
import IsotropicDrift.Proofs.UpdateMaskLocal.Inputs
import IsotropicDrift.Proofs.UpdateCovariance.State
import IsotropicDrift.Proofs.RunUnique.AEEq
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The inputs of the update on a run (Section 11)

On a run with the induction prefix, `UpdateRel` gives the standing facts of one realization, and
agreement of the stage data on the `1300 √d N_{n+8} r_n`-neighbourhood of an open set `W` below
the update gives agreement of the inputs of the update on `W` ("the mask, the selection and `f_0`
are determined within `C₁ N_{n+8} r`", from `update_inputs_local`).
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The reach `1300 √d N_{n+8} r_n` of the mask (`C₁ N_{n+8} r`, `C₁ = 1300 √d`). -/
@[expose] noncomputable def subLocMaskReach (p : ConstructionParams d) (n : ℕ) : ℝ :=
  1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n

theorem subLocMaskReach_nonneg (p : ConstructionParams d) (n : ℕ) :
    0 ≤ subLocMaskReach p n := by
  unfold subLocMaskReach ScaleParameters.r
  positivity

/-- Agreement below the update is inherited by subsets. -/
theorem RepairCtx.AgreeBelow.mono {c c' : RepairCtx d} {V V' : Set (Vec d)} {n : ℕ}
    (h : c.AgreeBelow c' V n) (hV : V' ⊆ V) : c.AgreeBelow c' V' n := by
  refine ⟨fun k hk => ?_, ae_restrict_of_ae_restrict_of_subset hV h.2.1,
    fun m hm => ae_restrict_of_ae_restrict_of_subset hV (h.2.2 m hm)⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.1 k hk
  have hlab : labelsMeeting V' (c.st k).labels = labelsMeeting V' (c'.st k).labels := by
    have key {H H' : Set (Label d)} (e : labelsMeeting V H = labelsMeeting V H') :
        labelsMeeting V' H ⊆ labelsMeeting V' H' := by
      rintro β ⟨hβ, y, hy, hyV⟩
      have hm : β ∈ labelsMeeting V H := ⟨hβ, y, hy, hV hyV⟩
      rw [e] at hm
      exact ⟨hm.1, y, hy, hyV⟩
    exact Subset.antisymm (key h2) (key h2.symm)
  have hpen : pendingMeeting V' (c.st k).pending = pendingMeeting V' (c'.st k).pending := by
    have key {H H' : Set (PendingEntry d)} (e : pendingMeeting V H = pendingMeeting V H') :
        pendingMeeting V' H ⊆ pendingMeeting V' H' := by
      rintro β ⟨hβ, y, hy, hyV⟩
      have hm : β ∈ pendingMeeting V H := ⟨hβ, y, hy, hV hyV⟩
      rw [e] at hm
      exact ⟨hm.1, y, hy, hyV⟩
    exact Subset.antisymm (key h3) (key h3.symm)
  exact ⟨ae_restrict_of_ae_restrict_of_subset hV h1, hlab, hpen,
    fun y hy => h4 y (hV hy)⟩

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → Realization d} {run : Run d} {n : ℕ}

include F

/-- The update data of a realization of a run satisfy the standing facts. -/
theorem side_of_run (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hRun : IsRunUpTo p kit P X run (n + 1))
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
      rep := hRun.state_representative n (Nat.le_succ n) ω
      pos := hρ
      skew := hskew
      off := hH3
      data := hdat }

/-- **The inputs of the update are local** (Section 11): agreement of the stage data on the
`1300 √d N_{n+8} r_n`-neighbourhood of the open set `W` below the update gives agreement of the
inputs of the update on `W`, and of `h_n`, `a`, `b_{m_n}` there. -/
theorem data_of_agreeBelow (hRun : IsRunUpTo p kit P X run (n + 1))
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
    maskAgree_of_agreeBelow F.base hRun hInd hω hω' hW hag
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
      (hRun.state_representative n (Nat.le_succ n) ω).1.continuousOn
      (hRun.state_representative n (Nat.le_succ n) ω').1.continuousOn (hWV hx)
  · filter_upwards [hfields, ha] with x h1 h2 hx
    unfold State.coeff gaugedCoeff
    rw [h2 hx, (h1 hx).1, (h1 hx).2.2.1]
  · filter_upwards [hfields, ha, hb] with x h1 h2 h3 hx
    obtain ⟨e1, e2, -, e4⟩ := h1 hx
    unfold State.residual gaugedDrift
    simp only [h2 hx, h3 hx, e1, e2, e4]

end SubLocScales

end IsotropicDrift.Construction

end
