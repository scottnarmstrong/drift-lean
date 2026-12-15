/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.StageBasics
public import IsotropicDrift.Construction.Locality
import IsotropicDrift.Proofs.RecordsBorelGroups.HierarchyCover
import IsotropicDrift.Proofs.RecordsBorelGroups.Tests

/-!
# The new labels, the pending family and the mask are measurable (Section 13)

On the listings of a stage `m` with its admitted groups: the labels `(x_α, r̃_α, m+1)` of the
admitted candidates, the continuing records and the omissions form measurable random
configurations, and the mask `𝒫_m^-` is a random open set.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
variable {p : ConstructionParams d} {c : Ω → RepairCtx d} {n m : ℕ}
variable {R : RbgRecords c n}

/-- A countably indexed family with measurable membership and measurable equality of its
members is listed. -/
theorem rbg_listed_of_family_eq {Ω Z J : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [Nonempty Z] [Countable J] {X : Ω → Set Z} {ℓ : J → Ω → Z} {S : Ω → Set J}
    (hℓ : ∀ i, Measurable (ℓ i)) (hS : ∀ i, Measurable fun ω => i ∈ S ω)
    (E : J → J → Ω → Prop) (hE : ∀ i k, Measurable (E i k))
    (hEq : ∀ ω, ∀ i ∈ S ω, ∀ k ∈ S ω, (ℓ i ω = ℓ k ω ↔ E i k ω))
    (hX : ∀ ω, (fun i => ℓ i ω) '' S ω = X ω) : RbgListed X := by
  classical
  have := Encodable.ofCountable J
  let T : Ω → Set J := fun ω => {i | i ∈ S ω ∧ ∀ k, Encodable.encode k < Encodable.encode i →
    k ∈ S ω → ¬ E k i ω}
  have hT : ∀ i, Measurable fun ω => i ∈ T ω := fun i =>
    (hS i).and (Measurable.forall fun k => measurable_const.imp ((hS k).imp (hE k i).not))
  refine rbg_listed_of_injOn (S := T) hℓ hT (fun ω i hi k hk he => ?_) fun ω => ?_
  · rcases lt_trichotomy (Encodable.encode i) (Encodable.encode k) with h | h | h
    · exact absurd ((hEq ω i hi.1 k hk.1).1 he) (hk.2 i h hi.1)
    · exact Encodable.encode_injective h
    · exact absurd ((hEq ω k hk.1 i hi.1).1 he.symm) (hi.2 k h hk.1)
  · rw [← hX ω]
    refine Subset.antisymm (image_mono fun i hi => hi.1) ?_
    rintro _ ⟨i, hi, rfl⟩
    have hex : ∃ N, ∃ k, k ∈ S ω ∧ Encodable.encode k = N ∧ ℓ k ω = ℓ i ω :=
      ⟨_, i, hi, rfl, rfl⟩
    obtain ⟨k, hk, hkN, hkeq⟩ := Nat.find_spec hex
    refine ⟨k, ⟨hk, fun a ha haS hEa => ?_⟩, hkeq⟩
    rw [hkN] at ha
    exact Nat.find_min hex ha ⟨a, haS, rfl, ((hEq ω a haS k hk).2 hEa).trans hkeq⟩

/-- The mask `𝒫_m^-` is a random open set (Section 13). -/
theorem rbg_open_mask (H : RbgData p c n) (hm : m ≤ n)
    (hA : ∀ j, Measurable fun ω => j ∈ R.S ω ∧ R.q j ω ∈ (c ω).activeAfter m)
    (hAsub : ∀ ω, ∀ q ∈ (c ω).activeAfter m, ∃ j ∈ R.S ω, R.q j ω = q) :
    RbgOpen fun ω => (c ω).mask m := by
  have he : (fun ω => (c ω).mask m) = fun ω =>
      ⋃ j ∈ {j | j ∈ R.S ω ∧ R.q j ω ∈ (c ω).activeAfter m},
        (c ω).regionAt m (eBall (R.y j ω)
          ((2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - R.date j)) * R.rad j ω)) := by
    funext ω
    ext x
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq, B, ⟨y, r, hleast, rfl⟩, hx⟩
      obtain ⟨j, hj, rfl⟩ := hAsub ω q hq
      obtain ⟨rfl, rfl⟩ := (R.least ω j hj _ _).1 hleast
      unfold recordBase at hx
      rw [R.q_date ω j] at hx
      exact ⟨j, ⟨hj, hq⟩, hx⟩
    · rintro ⟨j, ⟨hj, hq⟩, hx⟩
      refine ⟨R.q j ω, hq, _, ⟨R.y j ω, R.rad j ω, (R.least ω j hj _ _).2 ⟨rfl, rfl⟩, rfl⟩,
        ?_⟩
      unfold recordBase
      rwa [R.q_date ω j]
  rw [he]
  exact rbgOpen_biUnion hA fun j =>
    H.rbgOpen_regionAt hm (rbgOpen_eBall (R.hy j) ((R.hrad j).const_mul _))

namespace RbgStage

variable (St : RbgStage R m fun ω => (c ω).activeAfter m)

include St in
/-- The listed records which stay active after output `m + 1`. -/
theorem measurable_stays (hd : 0 < d) (H : RbgData p c n) (hm : m ≤ n)
    (hA : ∀ j, Measurable fun ω => j ∈ R.S ω ∧ R.q j ω ∈ (c ω).activeAfter m) (j : ℕ) :
    Measurable fun ω => j ∈ R.S ω ∧ R.q j ω ∈ (c ω).stays m := by
  have he : (fun ω => j ∈ R.S ω ∧ R.q j ω ∈ (c ω).stays m) = fun ω =>
      (j ∈ R.S ω ∧ R.q j ω ∈ (c ω).activeAfter m) ∧ m + 1 < R.date j + 9 ∧
        ∀ g, (g ∈ St.groups.S ω ∧ St.group g ω ∈ (c ω).admitted m) →
          ¬ ∃ k, k ∈ St.coreIdx g ω ∧ 2 * j ∈ St.cores.M k ω := by
    funext ω
    unfold RepairCtx.stays staysFrom
    rw [mem_ofPred_eq, R.q_date ω j]
    refine propext ⟨?_, ?_⟩
    · rintro ⟨hj, h1, h2, h3⟩
      refine ⟨⟨hj, h1⟩, h2, fun g hg h => ?_⟩
      exact h3 _ hg.2 ((St.mem_groupRecords_iff hg.1 hj).2 h)
    · rintro ⟨⟨hj, h1⟩, h2, h3⟩
      refine ⟨hj, h1, h2, fun γ hγ hq => ?_⟩
      have hγ' : γ ∈ (c ω).groups ((c ω).activeAfter m) m := hγ.2.1
      rw [← St.groups_image ω] at hγ'
      obtain ⟨g, hg, rfl⟩ := hγ'
      exact h3 g ⟨hg, hγ⟩ ((St.mem_groupRecords_iff hg hj).1 hq)
  rw [he]
  exact (hA j).and (measurable_const.and (Measurable.forall fun g =>
    (St.measurable_admitted hd H hm g).imp (Measurable.exists fun k =>
      (St.measurable_coreIdx g k).and (St.cores.hM k (2 * j))).not))

/-- Qualification of a listed candidate on the listings. -/
theorem qualifies_iff (a : ℕ) (ω : Ω) :
    Qualifies m (St.cand a ω) ↔
      ∃ b, b ∈ St.cands.M a ω ∧
        ∃ i, i ∈ St.cores.M b ω ∧ i % 2 = 0 ∧ R.date (i / 2) + 9 = m + 1 := by
  constructor
  · rintro ⟨co, ⟨b, hb, rfl⟩, q, ⟨i, hi, hiq⟩, hdate⟩
    obtain ⟨h2, rfl⟩ := rbgBase_eq_inl_iff.1 hiq
    rw [R.q_date ω _] at hdate
    exact ⟨b, hb, i, hi, h2, hdate⟩
  · rintro ⟨b, hb, i, hi, h2, hdate⟩
    refine ⟨St.core b ω, ⟨b, hb, rfl⟩, R.q (i / 2) ω,
      ⟨i, hi, rbgBase_eq_inl_iff.2 ⟨h2, rfl⟩⟩, ?_⟩
    rw [R.q_date ω _]
    exact hdate

/-- The `k`-th record vetoes the `a`-th candidate, on the listings. -/
@[expose] def VetoIdx (k a : ℕ) (ω : Ω) : Prop :=
  m + 1 ≤ R.date k + 4 ∧
    ((c ω).regionAt m (eBall (R.y k ω)
        ((2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - R.date k)) * R.rad k ω)) ∩
      (c ω).regionAt m (eBall (St.cands.c a ω)
        (6 * (cRad d * St.cands.r a ω)))).Nonempty

theorem measurable_vetoIdx (H : RbgData p c n) (hm : m ≤ n) (k a : ℕ) :
    Measurable (St.VetoIdx k a) :=
  measurable_const.and (rbg_measurable_inter_nonempty
    (H.rbgOpen_regionAt hm (rbgOpen_eBall (R.hy k) ((R.hrad k).const_mul _)))
    (H.rbgOpen_regionAt hm (rbgOpen_eBall (St.cands.hc a)
      (((St.cands.hr a).const_mul (cRad d)).const_mul 6))))

theorem vetoes_iff {k a : ℕ} {ω : Ω} (hk : k ∈ R.S ω) :
    (c ω).Vetoes ((c ω).activeAfter m) m (R.q k ω) (St.cand a ω) ↔
      R.q k ω ∈ (c ω).activeAfter m ∧ St.VetoIdx k a ω := by
  constructor
  · rintro ⟨hq, hdate, B, ⟨y, r, hleast, rfl⟩, hne⟩
    obtain ⟨rfl, rfl⟩ := (R.least ω k hk _ _).1 hleast
    rw [R.q_date ω k] at hdate
    unfold recordBase at hne
    rw [R.q_date ω k] at hne
    exact ⟨hq, hdate, hne⟩
  · rintro ⟨hq, hdate, hne⟩
    refine ⟨hq, ?_, _, ⟨R.y k ω, R.rad k ω, (R.least ω k hk _ _).2 ⟨rfl, rfl⟩, rfl⟩, ?_⟩
    · rw [R.q_date ω k]
      exact hdate
    · unfold recordBase
      rw [R.q_date ω k]
      exact hne

private theorem measurable_pendingEntry {kind : PendingKind} {q : Ω → Record d}
    {y : Ω → PDE.Vec d} {r : Ω → ℝ} {date : ℕ} (hdate : ∀ ω, (q ω).date = date)
    (hsites : ∀ B : Set (PDE.Vec d), MeasurableSet B →
      Measurable fun ω => ((q ω).sites : Set (PDE.Vec d)) ∩ B |>.encard)
    (hy : Measurable y) (hr : Measurable r) :
    Measurable fun ω => (⟨kind, q ω, y ω, r ω⟩ : PendingEntry d) := by
  refine Measurable.of_comap_le ?_
  change MeasurableSpace.comap (fun ω => (⟨kind, q ω, y ω, r ω⟩ : PendingEntry d))
    (MeasurableSpace.comap PendingEntry.toTuple inferInstance ⊔
      ⨆ (B : Set (PDE.Vec d)) (_ : MeasurableSet B),
        MeasurableSpace.comap (PendingEntry.siteCount B) inferInstance) ≤ _
  simp only [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, sup_le_iff, iSup_le_iff]
  refine ⟨?_, fun B hB => ?_⟩
  · refine Measurable.comap_le ?_
    have he : (PendingEntry.toTuple ∘ fun ω => (⟨kind, q ω, y ω, r ω⟩ : PendingEntry d)) =
        fun ω => (decide (kind = PendingKind.cont), date, y ω, r ω) := by
      funext ω
      simp only [Function.comp_apply, PendingEntry.toTuple, hdate]
    rw [he]
    exact measurable_const.prodMk (measurable_const.prodMk (hy.prodMk hr))
  · refine Measurable.comap_le ?_
    have he : (PendingEntry.siteCount B ∘ fun ω =>
        (⟨kind, q ω, y ω, r ω⟩ : PendingEntry d)) =
        fun ω => (((q ω).sites : Set (PDE.Vec d)) ∩ B).encard.toNat := by
      funext ω
      classical
      have h : (((q ω).sites : Set (PDE.Vec d)) ∩ B) =
          (((q ω).sites.filter (· ∈ B) : Finset (PDE.Vec d)) : Set (PDE.Vec d)) := by
        rw [Finset.coe_filter]
        rfl
      simp only [Function.comp_apply, PendingEntry.siteCount, h,
        encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
    rw [he]
    exact (measurable_from_top (f := ENat.toNat)).comp (hsites B hB)

include St in
/-- **The pending family of the next stage is listed** (Section 13). -/
theorem listed_pendingNext (hd : 0 < d) (H : RbgData p c n) (hm : m ≤ n)
    (hA : ∀ j, Measurable fun ω => j ∈ R.S ω ∧ R.q j ω ∈ (c ω).activeAfter m)
    (hAsub : ∀ ω, ∀ q ∈ (c ω).activeAfter m, ∃ j ∈ R.S ω, R.q j ω = q) :
    RbgListed fun ω => (c ω).pendingNext m := by
  have : Nonempty (PendingEntry d) := ⟨⟨PendingKind.cont, ⟨0, ∅⟩, 0, 0⟩⟩
  let fac : ℕ → ℝ := fun j => 2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - R.date j)
  -- continuing records are indexed by records, omissions by (candidate, record)
  let ℓ : ℕ ⊕ ℕ × ℕ → Ω → PendingEntry d := Sum.elim
    (fun j ω => ⟨PendingKind.cont, R.q j ω, R.y j ω, fac j * R.rad j ω⟩)
    (fun ak ω => ⟨PendingKind.omit, R.q ak.2 ω, St.cands.c ak.1 ω,
      6 * (cRad d * St.cands.r ak.1 ω)⟩)
  let S : Ω → Set (ℕ ⊕ ℕ × ℕ) := fun ω => {i | Sum.elim
    (fun j => j ∈ R.S ω ∧ R.q j ω ∈ (c ω).stays m)
    (fun ak => 9 ≤ m + 1 ∧ ak.1 ∈ St.cands.S ω ∧
      (∃ b, b ∈ St.cands.M ak.1 ω ∧
        ∃ i, i ∈ St.cores.M b ω ∧ i % 2 = 0 ∧ R.date (i / 2) + 9 = m + 1) ∧
      (ak.2 ∈ R.S ω ∧ R.q ak.2 ω ∈ (c ω).activeAfter m) ∧ St.VetoIdx ak.2 ak.1 ω) i}
  let kind : ℕ ⊕ ℕ × ℕ → Bool := Sum.elim (fun _ => true) fun _ => false
  let own : ℕ ⊕ ℕ × ℕ → ℕ := Sum.elim id Prod.snd
  let E : ℕ ⊕ ℕ × ℕ → ℕ ⊕ ℕ × ℕ → Ω → Prop := fun i k ω =>
    kind i = kind k ∧ own i = own k ∧ (ℓ i ω).baseCenter = (ℓ k ω).baseCenter ∧
      (ℓ i ω).baseRadius = (ℓ k ω).baseRadius
  have hℓ : ∀ i, Measurable (ℓ i) := by
    rintro (j | ⟨a, k⟩)
    · exact measurable_pendingEntry (fun ω => R.q_date ω j) (R.hsites j) (R.hy j)
        ((R.hrad j).const_mul _)
    · exact measurable_pendingEntry (fun ω => R.q_date ω k) (R.hsites k) (St.cands.hc a)
        (((St.cands.hr a).const_mul (cRad d)).const_mul 6)
  have hc : ∀ i, Measurable fun ω => (ℓ i ω).baseCenter := by
    rintro (j | ⟨a, k⟩)
    · exact R.hy j
    · exact St.cands.hc a
  have hr : ∀ i, Measurable fun ω => (ℓ i ω).baseRadius := by
    rintro (j | ⟨a, k⟩)
    · exact (R.hrad j).const_mul _
    · exact ((St.cands.hr a).const_mul (cRad d)).const_mul 6
  have hS : ∀ i, Measurable fun ω => i ∈ S ω := by
    rintro (j | ⟨a, k⟩)
    · exact St.measurable_stays hd H hm hA j
    · exact measurable_const.and ((St.cands.hS a).and ((Measurable.exists fun b =>
        (St.cands.hM a b).and (Measurable.exists fun i =>
          (St.cores.hM b i).and measurable_const)).and
            ((hA k).and (St.measurable_vetoIdx H hm k a))))
  have hown : ∀ ω, ∀ i ∈ S ω, own i ∈ R.S ω ∧ (ℓ i ω).owner = R.q (own i) ω := by
    rintro ω (j | ⟨a, k⟩) hi
    · exact ⟨hi.1, rfl⟩
    · exact ⟨hi.2.2.2.1.1, rfl⟩
  have hkind : ∀ ω i k, (ℓ i ω).kind = (ℓ k ω).kind ↔ kind i = kind k := by
    rintro ω (j | ⟨a, k⟩) (j' | ⟨a', k'⟩) <;> simp [ℓ, kind]
  refine rbg_listed_of_family_eq (ℓ := ℓ) (S := S) hℓ hS E (fun i k => ?_)
    (fun ω i hi k hk => ?_) fun ω => ?_
  · exact measurable_const.and (measurable_const.and
      (((hc i).eq (hc k)).and ((hr i).eq (hr k))))
  · obtain ⟨hiS, hio⟩ := hown ω i hi
    obtain ⟨hkS, hko⟩ := hown ω k hk
    constructor
    · intro h
      refine ⟨(hkind ω i k).1 (congrArg PendingEntry.kind h), ?_,
        congrArg PendingEntry.baseCenter h, congrArg PendingEntry.baseRadius h⟩
      have h' := congrArg PendingEntry.owner h
      rw [hio, hko] at h'
      exact R.injOn ω hiS hkS h'
    · rintro ⟨h1, h2, h3, h4⟩
      have h1' := (hkind ω i k).2 h1
      have h2' : (ℓ i ω).owner = (ℓ k ω).owner := by rw [hio, hko, h2]
      revert h1' h2' h3 h4
      generalize ℓ i ω = e
      generalize ℓ k ω = e'
      intro h3 h4 h1' h2'
      cases e
      cases e'
      simp only at h1' h2' h3 h4
      rw [h1', h2', h3, h4]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨(j | ⟨a, k⟩), hi, rfl⟩
      · refine Or.inl ⟨R.q j ω, hi.2, R.y j ω, R.rad j ω,
          (R.least ω j hi.1 _ _).2 ⟨rfl, rfl⟩, ?_⟩
        change (⟨PendingKind.cont, R.q j ω, R.y j ω, fac j * R.rad j ω⟩ : PendingEntry d) = _
        rw [R.q_date ω j]
      · obtain ⟨h9, ha, hq, hk, hv⟩ := hi
        refine Or.inr ⟨h9, St.cand a ω, ?_, (St.qualifies_iff a ω).2 hq, R.q k ω,
          (St.vetoes_iff hk.1).2 ⟨hk.2, hv⟩, rfl⟩
        rw [← St.cands_image ω]
        exact ⟨a, ha, rfl⟩
    · rintro e (⟨q, hq, y, r, hleast, rfl⟩ | ⟨h9, α, hα, hqual, q, hveto, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := hAsub ω q hq.1
        obtain ⟨rfl, rfl⟩ := (R.least ω j hj _ _).1 hleast
        refine ⟨Sum.inl j, ⟨hj, hq⟩, ?_⟩
        change (⟨PendingKind.cont, R.q j ω, R.y j ω, fac j * R.rad j ω⟩ : PendingEntry d) = _
        rw [R.q_date ω j]
      · rw [← St.cands_image ω] at hα
        obtain ⟨a, ha, rfl⟩ := hα
        obtain ⟨k, hk, rfl⟩ := hAsub ω q hveto.1
        have hv := (St.vetoes_iff hk).1 hveto
        exact ⟨Sum.inr (a, k), ⟨h9, ha, (St.qualifies_iff a ω).1 hqual, ⟨hk, hv.1⟩, hv.2⟩,
          rfl⟩

include St in
/-- **The new labels of the next generation are listed** (Section 13). -/
theorem listed_newLabels (hd : 0 < d) (H : RbgData p c n) (hm : m ≤ n) :
    RbgListed fun ω => (c ω).newLabels m := by
  have : Nonempty (Label d) := ⟨⟨0, 0, 0⟩⟩
  let ℓ : ℕ × ℕ → Ω → Label d := fun ga ω =>
    ⟨St.cands.c ga.2 ω, St.cands.r ga.2 ω, m + 1⟩
  let S : Ω → Set (ℕ × ℕ) := fun ω => {ga |
    (ga.1 ∈ St.groups.S ω ∧ St.group ga.1 ω ∈ (c ω).admitted m) ∧
      ga.2 ∈ St.groups.M ga.1 ω}
  have hℓ : ∀ i, Measurable (ℓ i) := by
    intro i
    refine measurable_comap_iff.2 ?_
    exact (St.cands.hc i.2).prodMk ((St.cands.hr i.2).prodMk measurable_const)
  refine rbg_listed_of_family_eq (ℓ := ℓ) (S := S) hℓ
    (fun i => (St.measurable_admitted hd H hm i.1).and (St.groups.hM i.1 i.2))
    (fun i k ω => St.cands.c i.2 ω = St.cands.c k.2 ω ∧
      St.cands.r i.2 ω = St.cands.r k.2 ω)
    (fun i k => ((St.cands.hc i.2).eq (St.cands.hc k.2)).and
      ((St.cands.hr i.2).eq (St.cands.hr k.2)))
    (fun ω i _ k _ => ?_) fun ω => ?_
  · simp only [ℓ, Label.mk.injEq, and_true]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨g, a⟩, ⟨hg, ha⟩, rfl⟩
      exact ⟨St.group g ω, hg.2, St.cand a ω, ⟨a, ha, rfl⟩, rfl⟩
    · rintro β ⟨γ, hγ, α, hα, rfl⟩
      have hγ' : γ ∈ (c ω).groups ((c ω).activeAfter m) m := hγ.2.1
      rw [← St.groups_image ω] at hγ'
      obtain ⟨g, hg, rfl⟩ := hγ'
      obtain ⟨a, ha, rfl⟩ := hα
      exact ⟨(g, a), ⟨⟨hg, hγ⟩, ha⟩, rfl⟩

end RbgStage

end IsotropicDrift.Proofs.RecordsBorelGroups

end
