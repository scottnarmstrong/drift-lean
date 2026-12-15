/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Proofs.UpdateMeasGeometry.OpenSets
import IsotropicDrift.Proofs.RecordsBorelGroups.Events
import IsotropicDrift.Proofs.RecordsBorelGroups.Activity
import IsotropicDrift.Proofs.RecordsBorelGroups.HierarchyCover
import IsotropicDrift.Proofs.RecordsBorelGroups.RunData
import IsotropicDrift.Proofs.UpdateMeasurable.LabelsListing
import IsotropicDrift.Proofs.UpdateMeasurable.ResidualField
import IsotropicDrift.Proofs.ContrLocality.HoleLocality
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.UnitB.Prefix
import IsotropicDrift.Proofs.Probability.GoodTails
import IsotropicDrift.Construction.HierarchyFacts

/-!
# The mask `𝒫_n^-` of a run through stage `n` is measurable (Section 13, Section 11)

The mask `𝒫_n^-` reads the states of the stages `k ≤ n` and the updated pairs of the stages
`k < n` only: replacing the updated pair of stage `n` (and all later ones) by the zero pair does
not change it.  For the truncated history the data of the repair are measurable for `F_{m_n}(ℝ^d)`
from the induction hypothesis through stage `n` and the locality of the updated pairs of the
*earlier* stages.  Hence over the realization space the mask is a union of the regions of a
measurably listed family of balls (`uam_mask_listing`), and such a union has a measurable graph
(`uam_measurableSet_graph_regions`).  This is the form needed inside a strong induction on the
stage.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Proofs.UpdateMeasurable IsotropicDrift.Proofs.RecordsBorelGroups
  IsotropicDrift.Proofs.UpdateMeasGeometry

namespace IsotropicDrift.Proofs.UpdateAMeas

variable {d : ℕ}

/-- The zero pair, whose residual vanishes identically. -/
private def uamZeroPair : FieldPair d := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩

/-- The history of a run with the updated pairs of the stages `k ≥ n` replaced by the zero
pair. -/
private noncomputable def uamTruncCtx (p : ConstructionParams d) (kit : Kit d) (run : Run d) (n : ℕ)
    (ω : Realization d) : RepairCtx d :=
  ⟨p, ω, fun h w => good p kit run h w ω, fun k => run.state k ω,
    fun k => if k < n then run.upd k ω else uamZeroPair⟩

/-- The families of active records up to output `n` do not read the updated pairs of the stages
`k ≥ n`. -/
private theorem uamTrunc_activeAfter (p : ConstructionParams d) (kit : Kit d) (run : Run d) (n : ℕ)
    (ω : Realization d) :
    ∀ m ≤ n, (uamTruncCtx p kit run n ω).activeAfter m =
      (RepairCtx.ofRun p (good p kit run) run ω).activeAfter m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hadm : ∀ A, (uamTruncCtx p kit run n ω).admittedWith A k =
        (RepairCtx.ofRun p (good p kit run) run ω).admittedWith A k := by
      intro A
      have hupd : (uamTruncCtx p kit run n ω).upd k =
          (RepairCtx.ofRun p (good p kit run) run ω).upd k := by
        change (if k < n then run.upd k ω else uamZeroPair) = run.upd k ω
        exact ite_eq_left (by omega)
      have he : (uamTruncCtx p kit run n ω).eNew k =
          (RepairCtx.ofRun p (good p kit run) run ω).eNew k := by
        unfold RepairCtx.eNew
        rw [hupd]
        rfl
      have hcores : ∀ A i, (uamTruncCtx p kit run n ω).coresAfter A k i =
          (RepairCtx.ofRun p (good p kit run) run ω).coresAfter A k i := by
        intro A i
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [RepairCtx.coresAfter, RepairCtx.coresAfter, ih]
          rfl
      have hgroups : ∀ A, (uamTruncCtx p kit run n ω).groups A k =
          (RepairCtx.ofRun p (good p kit run) run ω).groups A k := by
        intro A
        have hc : (uamTruncCtx p kit run n ω).cores A k =
            (RepairCtx.ofRun p (good p kit run) run ω).cores A k := hcores A _
        have hcand : (uamTruncCtx p kit run n ω).candidates A k =
            (RepairCtx.ofRun p (good p kit run) run ω).candidates A k := by
          unfold RepairCtx.candidates RepairCtx.candInputs
          rw [hc]
          rfl
        unfold RepairCtx.groups RepairCtx.groupInputs
        rw [hcand]
        rfl
      have h1 : ∀ γ, (uamTruncCtx p kit run n ω).T1 k γ ↔
          (RepairCtx.ofRun p (good p kit run) run ω).T1 k γ := fun γ => Iff.rfl
      ext γ
      have h2 : (uamTruncCtx p kit run n ω).T2 k γ ↔
          (RepairCtx.ofRun p (good p kit run) run ω).T2 k γ := by
        unfold RepairCtx.T2
        rw [he]
        exact Iff.rfl
      have h3 : (uamTruncCtx p kit run n ω).T3 k γ ↔
          (RepairCtx.ofRun p (good p kit run) run ω).T3 k γ := by
        unfold RepairCtx.T3
        rw [he]
        exact Iff.rfl
      change (9 ≤ k + 1 ∧ γ ∈ (uamTruncCtx p kit run n ω).groups A k ∧
          (uamTruncCtx p kit run n ω).T1 k γ ∧ (uamTruncCtx p kit run n ω).T2 k γ ∧
          (uamTruncCtx p kit run n ω).T3 k γ) ↔
        (9 ≤ k + 1 ∧ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).groups A k ∧
          (RepairCtx.ofRun p (good p kit run) run ω).T1 k γ ∧
          (RepairCtx.ofRun p (good p kit run) run ω).T2 k γ ∧
          (RepairCtx.ofRun p (good p kit run) run ω).T3 k γ)
      rw [hgroups, h1, h2, h3]
    change (uamTruncCtx p kit run n ω).recordsOfDate (k + 1) ∪
        staysFrom ((uamTruncCtx p kit run n ω).activeAfter k) k
          ((uamTruncCtx p kit run n ω).admittedWith
            ((uamTruncCtx p kit run n ω).activeAfter k) k) = _
    rw [ih (by omega), hadm]
    rfl

/-- The mask of the truncated history is the mask of the run. -/
private theorem uamTrunc_mask (p : ConstructionParams d) (kit : Kit d) (run : Run d) (n : ℕ)
    (ω : Realization d) :
    (uamTruncCtx p kit run n ω).mask n = (RepairCtx.ofRun p (good p kit run) run ω).mask n := by
  unfold RepairCtx.mask
  rw [uamTrunc_activeAfter p kit run n ω n le_rfl]
  rfl

/-- The data of the repair for the truncated history, from the induction hypothesis through
stage `n` and the locality of the updated pairs of the earlier stages. -/
private theorem uamTrunc_data (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ k < n, IsLocalFieldPair p.Lam (p.S.m (k + 1)) (9 * p.S.r (k + 1)) (run.upd k)) →
      @RbgData (RealSpace d p.Lam) (realSigmaOn p.Lam (p.S.m n) univ) d p
        (fun ω => uamTruncCtx p kit run n ω.1) n := by
  have hcov := rbg_forConstructionsK_of_forHierarchyScales (rbg_exists_obstacle_cover hd)
  have hlam := forConstructionsK_of_forParameters (d := d) forParameters_lam_le_c0
  refine (hcov.and hlam).mono ?_
  intro p kit Ω _ P X ⟨hC, hLam⟩ run n hrun hI hupd
  let _ : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m n) univ
  have hd0 : 0 < d := by omega
  have hm : ∀ k ≤ n, p.S.m k ≤ p.S.m n := fun k hk => scale_m_mono p hk
  have hadm : ∀ k ≤ n, ∀ ω : RealSpace d p.Lam,
      IsAdmissibleHierarchy p.S k (run.state k ω.1).labels := fun k hk ω =>
    ((hI k hk).h2 ω.1 ω.2).1
  have hstate : ∀ k ≤ n, IsLocalState p.Lam (p.S.m k) (12 * p.S.r k) (run.state k) :=
    fun k hk => (hI k hk).h1_state.1
  have hrep : ∀ k ≤ n, ∀ ω : RealSpace d p.Lam,
      (run.state k ω.1).fields.IsRepresentative := fun k hk ω =>
    hrun.state_representative k hk ω.1
  have hid : Measurable[(inferInstance : MeasurableSpace (RealSpace d p.Lam)),
      realSigmaOn p.Lam (p.S.m n) univ] (fun ω : RealSpace d p.Lam => ω) :=
    measurable_id
  have : Nonempty (Label d) := ⟨⟨0, 0, 0⟩⟩
  have hlabels : ∀ k ≤ n, RbgListed fun ω : RealSpace d p.Lam =>
      (run.state k ω.1).labels := by
    intro k hk
    obtain ⟨ℓ, S, hℓ, hS, hinj, himg⟩ := exists_labels_listing (hstate k hk)
      (hm k hk) (n := k) (fun ω => (hadm k hk ω).1) hid
    exact rbg_listed_of_injOn (X := fun ω : RealSpace d p.Lam => (run.state k ω.1).labels)
      (ℓ := ℓ) (S := S) hℓ (fun i => measurableSet_setOfPred.1 (hS i)) hinj himg
  refine
    { par := fun _ => rfl
      good := ?_
      adm := hadm
      labels := hlabels
      pending := ?_
      rho := ?_
      rho_cont := fun k hk ω => (hrep k hk ω).1
      rho_pos := fun k hk ω x => ((hI k hk).h3 ω.1 ω.2).2.2.1 x
      residual := ?_
      holeCover := ?_
      oldCover := ?_ }
  · intro k hk w
    have h := (hI k hk).h1_events.1 w
    exact measurableSet_setOfPred.1
      (realSigmaOn_le_realSigmaOn (hm k hk) (subset_univ _) _ h)
  · intro k hk x
    have h := ((hstate k hk) (Metric.ball 0 (‖x‖ + 1)) Metric.isOpen_ball
      Metric.isBounded_ball).2.2
    let E : Set (PendingEntry d) := {e | x ∈ eBall e.baseCenter e.baseRadius}
    have hE : MeasurableSet E := by
      have ht : Measurable (PendingEntry.toTuple (d := d)) :=
        measurable_iff_comap_le.mpr le_sup_left
      have hc : Measurable fun e : PendingEntry d => e.baseCenter :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp ht))
      have hr : Measurable fun e : PendingEntry d => e.baseRadius :=
        measurable_snd.comp (measurable_snd.comp (measurable_snd.comp ht))
      exact measurableSet_lt (rbg_measurable_norm_sub measurable_const hc) hr
    have hcount : Measurable fun ω : RealSpace d p.Lam =>
        (pendingMeeting (Metric.ball 0 (‖x‖ + 1)) (run.state k ω.1).pending ∩ E).encard :=
      (h E hE).mono (realSigmaOn_le_realSigmaOn (hm k hk) (subset_univ _)) le_rfl
    have he : (fun ω : RealSpace d p.Lam =>
        ∃ e ∈ (run.state k ω.1).pending, x ∈ eBall e.baseCenter e.baseRadius) =
        fun ω => (pendingMeeting (Metric.ball 0 (‖x‖ + 1))
          (run.state k ω.1).pending ∩ E).encard ≠ 0 := by
      funext ω
      refine propext ?_
      rw [Set.encard_ne_zero]
      constructor
      · rintro ⟨e, he, hx⟩
        refine ⟨e, ⟨he, x, hx, ?_⟩, hx⟩
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_add_one _
      · rintro ⟨e, ⟨he, -⟩, hx⟩
        exact ⟨e, he, hx⟩
    change Measurable fun ω : RealSpace d p.Lam =>
      ∃ e ∈ (run.state k ω.1).pending, x ∈ eBall e.baseCenter e.baseRadius
    rw [he]
    exact (measurable_from_top (f := fun t : ℕ∞ => t ≠ 0)).comp hcount
  · intro k hk x
    exact rbg_measurable_eval_of_measField
      (measField_state_rho (hstate k hk) (hm k hk) (hrep k hk) hid)
      (fun ω => (hrep k hk ω).1) x
  · intro k hk
    by_cases h : k < n
    · let st' : Realization d → State d := fun ω => ⟨run.upd k ω, ∅, ∅⟩
      have hst' : IsLocalState p.Lam (p.S.m (k + 1)) (9 * p.S.r (k + 1)) st' := by
        intro V hV hVb
        refine ⟨hupd k h V hV hVb, fun E _ => ?_, fun E _ => ?_⟩
        · have h0 : (fun ω : RealSpace d p.Lam =>
              (labelsMeeting V (st' ω.1).labels ∩ E).encard) = fun _ => 0 := by
            funext ω
            simp [st', labelsMeeting]
          rw [h0]
          exact measurable_const
        · have h0 : (fun ω : RealSpace d p.Lam =>
              (pendingMeeting V (st' ω.1).pending ∩ E).encard) = fun _ => 0 := by
            funext ω
            simp [st', pendingMeeting]
          rw [h0]
          exact measurable_const
      have he : (fun ω : RealSpace d p.Lam => (uamTruncCtx p kit run n ω.1).eNew k) =
          fun ω x => (st' ω.1).residual ω.1 (p.S.m (k + 1)) x := by
        funext ω
        have hu : (uamTruncCtx p kit run n ω.1).upd k = run.upd k ω.1 := by
          change (if k < n then run.upd k ω.1 else uamZeroPair) = run.upd k ω.1
          exact ite_eq_left h
        unfold RepairCtx.eNew
        rw [hu]
        rfl
      change MeasVecField fun ω : RealSpace d p.Lam => (uamTruncCtx p kit run n ω.1).eNew k
      rw [he]
      exact measVecField_state_residual hst' (hm (k + 1) h) hLam.1
        (fun ω => hrun.upd_representative k h ω.1) hid hd0 (hm (k + 1) h)
    · have he : (fun ω : RealSpace d p.Lam => (uamTruncCtx p kit run n ω.1).eNew k) =
          fun _ _ => 0 := by
        funext ω x
        have hu : (uamTruncCtx p kit run n ω.1).upd k = uamZeroPair := by
          change (if k < n then run.upd k ω.1 else uamZeroPair) = uamZeroPair
          exact ite_eq_right h
        unfold RepairCtx.eNew
        rw [hu]
        funext i
        simp [uamZeroPair, FieldPair.residual, IsotropicDrift.gaugedDrift]
      change MeasVecField fun ω : RealSpace d p.Lam => (uamTruncCtx p kit run n ω.1).eNew k
      rw [he]
      exact fun _ => MeasField.zero
  · intro k hk
    exact hC k (fun ω : RealSpace d p.Lam => (run.state k ω.1).labels) (hadm k hk)
      (hlabels k hk) (1.2 * cRad d) (holeList_scale_bounds hd).1
      (holeList_scale_bounds hd).2
      (fun β => ⟨β, β.center, 1.2 * (cRad d * β.radius)⟩)
      (by
        have ht : Measurable (Label.toTuple (d := d)) := comap_measurable _
        apply measurable_comap_iff.mpr
        exact measurable_id.prodMk ((measurable_fst.comp ht).prodMk
          (((measurable_fst.comp (measurable_snd.comp ht)).const_mul (cRad d)).const_mul 1.2)))
      (fun _ => rfl) (fun ω => holeList_isRescaledList (hadm k hk ω).1)
  · intro k hk
    have hA : (1 : ℝ) ≤ 2 * cAttach d :=
      (holeList_scale_bounds hd).1.trans (holeList_scale_bounds hd).2
    exact hC k (fun ω : RealSpace d p.Lam => (run.state k ω.1).labels) (hadm k hk)
      (hlabels k hk) 1 le_rfl hA (fun β => ⟨β, β.center, β.radius⟩)
      (by
        have ht : Measurable (Label.toTuple (d := d)) := comap_measurable _
        apply measurable_comap_iff.mpr
        exact measurable_id.prodMk ((measurable_fst.comp ht).prodMk
          (measurable_fst.comp (measurable_snd.comp ht))))
      (fun _ => rfl) (fun ω => nominalList_isRescaledList (hadm k hk ω).1)

/-- **The listing of the active records of stage `n`**: along a run through stage `n`, with the
updated pairs of the earlier stages local, the mask is a union over a measurably listed random set
of balls `B_j` of the regions `I_n(B_j)`. -/
theorem uam_mask_listing (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ k < n, IsLocalFieldPair p.Lam (p.S.m (k + 1)) (9 * p.S.r (k + 1)) (run.upd k)) →
      let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m n) univ
      ∃ (c : ℕ → RealSpace d p.Lam → PDE.Vec d) (r : ℕ → RealSpace d p.Lam → ℝ)
        (A : RealSpace d p.Lam → Set ℕ),
        (∀ j, Measurable (c j)) ∧ (∀ j, Measurable (r j)) ∧
        (∀ j, MeasurableSet {ω | j ∈ A ω}) ∧
        ∀ ω : RealSpace d p.Lam,
          (RepairCtx.ofRun p (good p kit run) run ω.1).mask n =
            ⋃ j ∈ A ω, region (holes p (run.state n ω.1).labels) (eBall (c j ω) (r j ω)) := by
  refine (uamTrunc_data hd).mono ?_
  intro p kit Ω _ P X hdata run n hrun hI hupd
  have H := hdata run n hrun hI hupd
  let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m n) univ
  obtain ⟨R, St, hA, -⟩ := rbg_exists_repair_groups hd H le_rfl
  refine ⟨R.y, fun j ω => (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - R.date j)) * R.rad j ω,
    fun ω => {j | j ∈ R.S ω ∧ R.q j ω ∈ (uamTruncCtx p kit run n ω.1).activeAfter n},
    R.hy, fun j => (R.hrad j).const_mul _, fun j => measurableSet_setOfPred.2 (hA j),
    fun ω => ?_⟩
  rw [← uamTrunc_mask p kit run n ω.1]
  have hsub := rbg_activeAfter_listed R (le_refl n) ω
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨q, hq, B, ⟨y, r, hleast, rfl⟩, hx⟩
    obtain ⟨j, hj, rfl⟩ := hsub q hq
    obtain ⟨rfl, rfl⟩ := (R.least ω j hj _ _).1 hleast
    unfold recordBase at hx
    rw [R.q_date ω j] at hx
    exact ⟨j, ⟨hj, hq⟩, hx⟩
  · rintro ⟨j, ⟨hj, hq⟩, hx⟩
    refine ⟨R.q j ω, hq, _, ⟨R.y j ω, R.rad j ω, (R.least ω j hj _ _).2 ⟨rfl, rfl⟩, rfl⟩, ?_⟩
    unfold recordBase
    rw [R.q_date ω j]
    exact hx

/-- **A union of regions of listed balls has a measurable graph**, for holes listed with listed
carriers. -/
theorem uam_measurableSet_graph_regions {Ω : Type*} [MeasurableSpace Ω]
    {c : ℕ → Ω → PDE.Vec d} {r : ℕ → Ω → ℝ} {A : Ω → Set ℕ} (hc : ∀ j, Measurable (c j))
    (hr : ∀ j, Measurable (r j)) (hA : ∀ j, MeasurableSet {ω | j ∈ A ω})
    {D : ℕ → Ω → Hole d} {SH : Ω → Set ℕ} {H : Ω → Set (Hole d)}
    (hS : ∀ k, MeasurableSet {ω | k ∈ SH ω}) (himg : ∀ ω, (fun k => D k ω) '' SH ω = H ω)
    (hDc : ∀ k, Measurable fun ω => (D k ω).rootCenter)
    (hDr : ∀ k, Measurable fun ω => (D k ω).rootRadius)
    (hDg : ∀ k, MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (D k q.1).carrier}) :
    MeasurableSet {q : Ω × PDE.Vec d |
      q.2 ∈ ⋃ j ∈ A q.1, region (H q.1) (eBall (c j q.1) (r j q.1))} := by
  have he : {q : Ω × PDE.Vec d | q.2 ∈ ⋃ j ∈ A q.1, region (H q.1) (eBall (c j q.1) (r j q.1))} =
      ⋃ j, (Prod.fst ⁻¹' {ω | j ∈ A ω}) ∩
        ({q | q.2 ∈ eBall (c j q.1) (r j q.1)} ∪
          ⋃ k, (Prod.fst ⁻¹' ({ω | k ∈ SH ω} ∩ {ω | (eBall (D k ω).rootCenter
              (1.85 * (D k ω).rootRadius) ∩ eBall (c j ω) (r j ω)).Nonempty})) ∩
            {q | q.2 ∈ (D k q.1).carrier}) := by
    ext ⟨ω, x⟩
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, mem_inter_iff, mem_preimage, mem_union,
      region]
    refine exists_congr fun j => and_congr_right fun _ => or_congr_right ?_
    constructor
    · rintro ⟨h, hh, hne, hx⟩
      rw [← himg ω] at hh
      obtain ⟨k, hk, rfl⟩ := hh
      exact ⟨k, ⟨hk, hne⟩, hx⟩
    · rintro ⟨k, ⟨hk, hne⟩, hx⟩
      exact ⟨D k ω, himg ω ▸ ⟨k, hk, rfl⟩, hne, hx⟩
  rw [he]
  refine MeasurableSet.iUnion fun j => (measurable_fst (hA j)).inter
    ((measurableSet_graph_eBall (hc j) (hr j)).union (MeasurableSet.iUnion fun k => ?_))
  have h185 : Measurable fun ω => 1.85 * (D k ω).rootRadius := (hDr k).const_mul _
  exact (measurable_fst ((hS k).inter
    (measurableSet_eBall_inter_nonempty (hDc k) h185 (hc j) (hr j)))).inter (hDg k)

end IsotropicDrift.Proofs.UpdateAMeas

end
