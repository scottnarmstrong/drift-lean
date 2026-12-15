/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.LabelCount
import IsotropicDrift.Proofs.UpdateRecords.Prefix
import IsotropicDrift.Proofs.UpdateRecords.History
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.UpdateRecords.Sizes
import IsotropicDrift.Proofs.UpdateRecords.Pending
import IsotropicDrift.Proofs.RecordsBuild.PendingMask
import IsotropicDrift.Proofs.Probability.ContactRecords
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# Graph node `i.upd.pending`

Section 11, item (R1): on every realization `⋃𝒫_n ⊆ 𝒫_n^-`; a continuing entry of
`𝒫_n` has an owner `q`, active after output `n`, with `B_q(n) ⊆ B_q(n+1)`; an omission has base
`B = B_{6 r̂_α}(x_α)`, `α` vetoed at output `n` by an owner `q` with `h_q ≥ n - 4`, and
`B ⊆ B_q(n+1)`, so `I_n(B) ⊆ I_n(B_q(n+1)) ⊆ 𝒫_n^-`.

`Construction.update_record_pending` assumes all of `𝒮(n)`.  As the paper says, only (H2) is
used, for the labels of generation below `n`: these are the labels of stage `n - 1`.
`graphNode_i_upd_pending` assumes (H2) at stage `n - 1` only, and
`graphNode_i_upd_pending_of_h2` assumes (H2) at stage `n`.  The run is needed through stage `n`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.Construction

variable {d : ℕ}

/-- (R1) at parameters satisfying the thresholds of the records, for the stage `m + 1`, from
(H2) at stage `m`. -/
private theorem graphNode_pending_step {p : ConstructionParams d} {kit : Kit d} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {m : ℕ}
    (hF : UpdateRecords.Facts p) (hRun : IsRunUpTo p kit P X run (m + 1))
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω)
    (hm : IsAdmissibleHierarchy p.S m (run.state m ω).labels ∧
      LabelCountFive p.S (run.state m ω).labels) :
    let c := RepairCtx.ofRun p (good p kit run) run ω
    ∀ e ∈ (run.state (m + 1) ω).pending,
      e.owner ∈ c.activeAfter (m + 1) ∧
      (e.kind = PendingKind.cont →
        c.IsBase e.owner (m + 1) (eBall e.baseCenter e.baseRadius)) ∧
      (e.kind = PendingKind.omit →
        ∃ α ∈ c.candidates (c.activeAfter m) m,
          e.baseCenter = α.center ∧ e.baseRadius = 6 * (cRad d * α.radius) ∧
            c.Vetoes (c.activeAfter m) m e.owner α) ∧
      ∃ B, c.IsBase e.owner (m + 2) B ∧ eBall e.baseCenter e.baseRadius ⊆ B ∧
        c.regionAt (m + 1) (eBall e.baseCenter e.baseRadius) ⊆ c.regionAt (m + 1) B ∧
        c.regionAt (m + 1) B ⊆ c.mask (m + 1) := by
  intro c e he
  have hd : 0 < d := by have := hF.dim; omega
  rw [(hRun.step m (Nat.lt_succ_self m) ω hω).2.2.1] at he
  have hfin : ∀ (q : Record d) (B E : Set (Vec d)), q ∈ c.activeAfter (m + 1) →
      c.IsBase q (m + 2) B → E ⊆ B →
      ∃ B, c.IsBase q (m + 2) B ∧ E ⊆ B ∧
        c.regionAt (m + 1) E ⊆ c.regionAt (m + 1) B ∧
        c.regionAt (m + 1) B ⊆ c.mask (m + 1) := fun q B E hq hB hE =>
    ⟨B, hB, hE, UpdateRecords.region_mono hE, region_base_subset_mask hq hB⟩
  rcases (show e ∈ c.continuing m ∨ e ∈ c.omissions m from he) with he | he
  · obtain ⟨q, hq, y, r, hy, rfl⟩ := he
    have hqa : q ∈ c.activeAfter (m + 1) := UpdateRecords.stays_subset_activeAfter hq
    have hrec := (UpdateRecords.activeAfter_record hqa).1
    have hr : 0 ≤ r :=
      (UpdateRecords.bRad_pos c hd _ (hierarchy_radius_pos _ _)).le.trans
        (UpdateRecords.IsRecord.bRad_le_radius hd hrec
          (UpdateRecords.bRad_pos c hd _ (hierarchy_radius_pos _ _)) hy)
    refine ⟨hqa, fun _ => ⟨y, r, hy, rfl⟩, fun h => (nomatch h),
      hfin q (recordBase q (m + 2) y r) _ hqa ⟨y, r, hy, rfl⟩ fun x hx => ?_⟩
    have hx' : vecEuclideanNorm (x - y) <
        (2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - q.date)) * r := hx
    change vecEuclideanNorm (x - y) < (2.1 + 0.01 * (((m + 2 : ℕ) : ℝ) - q.date)) * r
    refine hx'.trans_le (mul_le_mul_of_nonneg_right ?_ hr)
    push_cast
    linarith only
  · obtain ⟨h9, α, hα, _, q, hveto, rfl⟩ := he
    have hqA : q ∈ c.activeAfter m := hveto.1
    have hqd : m + 1 ≤ q.date + 4 := hveto.2.1
    have hq := UpdateRecords.activeAfter_record hqA
    have hnot : ∀ γ ∈ c.admitted m, q ∉ groupRecords γ := fun γ hγ hqγ => by
      have h := ((contactGroup_records (c := c) hd hm.1 hγ).2.2 q hqγ).2.2
      omega
    have hqS : q ∈ c.stays m := ⟨hqA, hqd.trans_lt (by omega), hnot⟩
    have hqa : q ∈ c.activeAfter (m + 1) := UpdateRecords.stays_subset_activeAfter hqS
    have hholes := hF.holeFacts m _ hm.1
    have hm8 : 8 ≤ m := by omega
    have hα' := hF.candidates c rfl m hm8 hm.1 hm.2 α hα
    have hsize : 12 * (cRad d * α.radius) +
        3.7 * (3 * (p.S.r (m - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r m)) ≤
        0.01 * c.bRad q.date := by
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
      have hpro := UpdateRecords.omission_protrusion p.S hF.base hF.const hd j
      have hjh : p.S.r j ≤ p.S.r q.date := hierarchy_radius_mono p.S (by omega)
      have hcR : 0 ≤ cRad d := by unfold cRad; positivity
      have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα' hcR)
        (by norm_num : (0 : ℝ) ≤ 12)
      have h₂ : 66 * Real.sqrt d * p.S.r j ≤ 66 * Real.sqrt d * p.S.r q.date :=
        mul_le_mul_of_nonneg_left hjh (by positivity)
      rw [show j + 3 - 1 = j + 2 by omega]
      change _ ≤ 0.01 * (66 * Real.sqrt d * p.S.r q.date)
      linarith only [h₁, h₂, hpro]
    obtain ⟨B, hB, hsub⟩ := omission_base_subset (c := c) hd (m := m) hholes.disjoint
      (fun E hE => (hholes.hole E hE).2.2.2.1)
      (fun E hE => (hholes.hole E hE).2.2.2.2.2.1)
      (mul_nonneg (by norm_num) (mul_nonneg
        (Real.rpow_nonneg (hierarchy_radius_pos p.S _).le _) (hierarchy_radius_pos p.S _).le))
      hveto hsize
    exact ⟨hqa, fun h => (nomatch h), fun _ => ⟨α, hα, rfl, rfl, hveto⟩,
      hfin q B _ hqa hB hsub⟩

/-- **`i.upd.pending`**, (R1) (Section 11), on every realization, from the run
through stage `n` and (H2) for the stage before `n` only. -/
theorem graphNode_i_upd_pending :
    ForConstructionsK fun p kit _ _ P (X : _ → Realization d) => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n →
      ∀ ω : Realization d,
        (∀ m, m + 1 = n → InRealizationSpace p.Lam ω →
          IsAdmissibleHierarchy p.S m (run.state m ω).labels ∧
            LabelCountFive p.S (run.state m ω).labels) →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        pendingMaterial (holes p (run.state n ω).labels) (run.state n ω).pending ⊆ c.mask n ∧
        ∀ e ∈ (run.state n ω).pending,
          e.owner ∈ c.activeAfter n ∧
          (e.kind = PendingKind.cont → c.IsBase e.owner n (eBall e.baseCenter e.baseRadius)) ∧
          (e.kind = PendingKind.omit → ∃ m, m + 1 = n ∧
            ∃ α ∈ c.candidates (c.activeAfter m) m,
              e.baseCenter = α.center ∧ e.baseRadius = 6 * (cRad d * α.radius) ∧
                c.Vetoes (c.activeAfter m) m e.owner α) ∧
          ∃ B, c.IsBase e.owner (n + 1) B ∧ eBall e.baseCenter e.baseRadius ⊆ B ∧
            c.regionAt n (eBall e.baseCenter e.baseRadius) ⊆ c.regionAt n B ∧
            c.regionAt n B ⊆ c.mask n := by
  refine UpdateRecords.forConstructionsK_of_facts
    fun p hF kit Ω _ P X run n hRun ω hH2 => ?_
  intro c
  have hempty : run.state n ω = State.initial → (run.state n ω).pending = ∅ :=
    fun h => by rw [h]; rfl
  have hmain : ∀ e ∈ (run.state n ω).pending,
      e.owner ∈ c.activeAfter n ∧
      (e.kind = PendingKind.cont → c.IsBase e.owner n (eBall e.baseCenter e.baseRadius)) ∧
      (e.kind = PendingKind.omit → ∃ m, m + 1 = n ∧
        ∃ α ∈ c.candidates (c.activeAfter m) m,
          e.baseCenter = α.center ∧ e.baseRadius = 6 * (cRad d * α.radius) ∧
            c.Vetoes (c.activeAfter m) m e.owner α) ∧
      ∃ B, c.IsBase e.owner (n + 1) B ∧ eBall e.baseCenter e.baseRadius ⊆ B ∧
        c.regionAt n (eBall e.baseCenter e.baseRadius) ⊆ c.regionAt n B ∧
        c.regionAt n B ⊆ c.mask n := by
    intro e he
    by_cases hω : InRealizationSpace p.Lam ω
    swap
    · rw [hempty (UpdateRecords.state_off hRun hω le_rfl)] at he
      exact (notMem_empty e he).elim
    cases n with
    | zero =>
      rw [hempty (hRun.state_zero ω)] at he
      exact (notMem_empty e he).elim
    | succ m =>
      obtain ⟨h1, h2, h3, h4⟩ :=
        graphNode_pending_step hF hRun hω (hH2 m rfl hω) e he
      exact ⟨h1, h2, fun h => ⟨m, rfl, h3 h⟩, h4⟩
  refine ⟨fun x hx => ?_, hmain⟩
  obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨_, _, _, B, _, _, h1, h2⟩ := hmain e he
  exact h2 (h1 hx)

/-- (H2) at stage `n` gives (H2) at every earlier stage of the run. -/
theorem graphNode_h2_earlier {p : ConstructionParams d} {kit : Kit d} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n h : ℕ}
    (hRun : IsRunUpTo p kit P X run n) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hh : h ≤ n)
    (h2 : IsAdmissibleHierarchy p.S n (run.state n ω).labels ∧
      LabelCountFive p.S (run.state n ω).labels) :
    IsAdmissibleHierarchy p.S h (run.state h ω).labels ∧
      LabelCountFive p.S (run.state h ω).labels := by
  obtain ⟨⟨⟨hpos, hfin⟩, hsep, hwin, hcount⟩, hfive⟩ := h2
  have hsub := UpdateRecords.labels_mono hRun hω hh
  have hsubset (k : ℕ) (y : Vec d) :
      {β ∈ (run.state h ω).labels | β.generation = k ∧ β.center ∈ cube y (p.S.r k)} ⊆
        {β ∈ (run.state n ω).labels | β.generation = k ∧ β.center ∈ cube y (p.S.r k)} :=
    fun β hβ => ⟨hsub hβ.1, hβ.2⟩
  refine ⟨⟨⟨fun β hβ => ?_, fun E hE => ?_⟩, fun β hβ β' hβ' => ?_, fun β hβ => ?_,
    fun k y => ?_⟩, fun k y => ?_⟩
  · exact ⟨(hpos β (hsub hβ)).1, (hpos β (hsub hβ)).2.1,
      UpdateRecords.generation_le hRun hω hh β hβ⟩
  · exact (hfin E hE).subset fun β hβ => ⟨hsub hβ.1, hβ.2⟩
  · exact hsep β (hsub hβ) β' (hsub hβ')
  · exact hwin β (hsub hβ)
  · exact (encard_le_encard (hsubset k y)).trans (hcount k y)
  · exact (encard_le_encard (hsubset k y)).trans (hfive k y)

/-- **`i.upd.pending`** with (H2) at stage `n` as the only clause of `𝒮(n)`. -/
theorem graphNode_i_upd_pending_of_h2 :
    ForConstructionsK fun p kit _ _ P (X : _ → Realization d) => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n →
      ∀ ω : Realization d,
        (InRealizationSpace p.Lam ω →
          IsAdmissibleHierarchy p.S n (run.state n ω).labels ∧
            LabelCountFive p.S (run.state n ω).labels) →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        pendingMaterial (holes p (run.state n ω).labels) (run.state n ω).pending ⊆ c.mask n ∧
        ∀ e ∈ (run.state n ω).pending,
          e.owner ∈ c.activeAfter n ∧
          (e.kind = PendingKind.cont → c.IsBase e.owner n (eBall e.baseCenter e.baseRadius)) ∧
          (e.kind = PendingKind.omit → ∃ m, m + 1 = n ∧
            ∃ α ∈ c.candidates (c.activeAfter m) m,
              e.baseCenter = α.center ∧ e.baseRadius = 6 * (cRad d * α.radius) ∧
                c.Vetoes (c.activeAfter m) m e.owner α) ∧
          ∃ B, c.IsBase e.owner (n + 1) B ∧ eBall e.baseCenter e.baseRadius ⊆ B ∧
            c.regionAt n (eBall e.baseCenter e.baseRadius) ⊆ c.regionAt n B ∧
            c.regionAt n B ⊆ c.mask n := by
  intro κ
  refine (graphNode_i_upd_pending κ).mono fun _ h => h.mono fun _ h => h.mono fun _ h =>
    h.mono fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono fun _ h =>
    h.mono fun _ h => ?_
  intro K h1 h2 h3 h4 h5 E h6 h7 h8 α hα hαd
  refine (h K h1 h2 h3 h4 h5 E h6 h7 h8 α hα hαd).mono fun _ h => h.mono fun _ h => ?_
  intro S hS Lam hLam hLamη Ω _ P _ a bs e1 e2 e3 e4 e5 kit hkit run n hRun ω hH2
  exact h S hS Lam hLam hLamη Ω P a bs e1 e2 e3 e4 e5 kit hkit run n hRun ω
    fun m hm hω => graphNode_h2_earlier hRun hω (by omega) (hH2 hω)

end IsotropicDrift.GraphNodes

end
