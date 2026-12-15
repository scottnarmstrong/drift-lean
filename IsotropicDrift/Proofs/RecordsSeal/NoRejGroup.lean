/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.RecordsSeal.NoRejCand
import IsotropicDrift.Proofs.RecordsSeal.NoRejectionCore
import IsotropicDrift.Proofs.RecordsSeal.Geom
import IsotropicDrift.Proofs.RecordsSeal.RecordCount
import IsotropicDrift.Proofs.InductionStep.EventsLocal
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.UpdateRecords.Records

/-!
# `p.records`, step 3: no rejection in the merge of groups (Section 13)

An input ball `B̄_{2L^{-1/4}T}(x_α)` of the merge of groups, with weight the number of cores of the
candidate `α`, meeting a cube about `z` is retained: the inputs within the discard distance are
balls of candidates whose cores carry records of the window with raw clusters meeting `z + 58T□₀`,
and distinct cores have disjoint ancestries.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- **No rejection, groups** (Section 13). -/
theorem recordsSeal_groupInputs_retained (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ}
    {ug uca T Rw : ℝ} {N : ℕ} (hn : 8 ≤ n) (hRw : 0 < Rw) (hb : ∀ h, 0 < c.bRad h)
    (hInG : IsMergeInput ug (c.groupInputs (c.activeAfter n) n))
    (hCand : IsMergeInput uca (c.candidates (c.activeAfter n) n))
    (hCoreData : ∀ α ∈ c.candidates (c.activeAfter n) n, ∀ co ∈ α.ancestry,
      co.carrier ⊆ α.carrier ∧ (∃ q, Sum.inl q ∈ co.ancestry) ∧
        ∀ q, Sum.inl q ∈ co.ancestry → q ∈ c.recordsOfDate q.date ∧ n + 1 ≤ q.date + 9 ∧
          q.date + 5 ≤ n + 1 ∧ c.cluster q ⊆ co.carrier)
    (hcodisj : ∀ co ∈ c.cores (c.activeAfter n) n, ∀ co' ∈ c.cores (c.activeAfter n) n,
      co ≠ co' → Disjoint co.ancestry co'.ancestry)
    (hcores : ∀ α ∈ c.candidates (c.activeAfter n) n, ∀ co ∈ α.ancestry,
      co ∈ c.cores (c.activeAfter n) n)
    (hfinanc : ∀ α ∈ c.candidates (c.activeAfter n) n, α.ancestry.Finite)
    (hs : Rw + 2 * ((c.p.capW0 n : ℝ) ^ 2 * (4 * 4 + 4) ^ c.p.capW0 n * ug + 3 * ug + uca) ≤
      58 * T)
    (hNW0 : 5 * (N - 1) ≤ c.p.capW0 n)
    (hcap : ∀ h, n ≤ h + 8 → h + 5 ≤ n + 1 → c.p.S.capN (h + 8) ≤ N)
    (hcnt : ∀ h, h ≤ n → n ≤ h + 8 →
      {S | c.IsRawSites h S ∧
        (c.clusterSet h S ∩ cube (latticePoint z) (58 * T)).Nonempty}.encard <
          c.p.S.capN (h + 8))
    {B : GroupBall d} (hB : B ∈ c.groupInputs (c.activeAfter n) n)
    (hmeet : (B.carrier ∩ cube (latticePoint z) Rw).Nonempty) :
    ∃ M ∈ c.groups (c.activeAfter n) n, B.carrier ⊆ M.carrier ∧ B.ancestry ⊆ M.ancestry := by
  classical
  set s0 : ℝ := (c.p.capW0 n : ℝ) ^ 2 * (4 * 4 + 4) ^ c.p.capW0 n * ug with hs0
  obtain ⟨y0, hy0B, hy0⟩ := hmeet
  obtain ⟨hfin, hcard⟩ := recordsSeal_relRecords_ncard_le c (E := cube (latticePoint z) (58 * T))
    hn hcap hcnt
  have hu_all : ∀ B' ∈ c.groupInputs (c.activeAfter n) n, B'.radius ≤ ug :=
    fun B' hB' => (hInG.1 B' hB').2.1
  have hgB : ∀ B' ∈ c.groupInputs (c.activeAfter n) n, ∃ α ∈ c.candidates (c.activeAfter n) n,
      B'.center = α.center ∧ B'.ancestry = {α} ∧ B'.weight = α.ancestry.ncard := by
    rintro B' ⟨-, α, hα, -, -, rfl⟩
    exact ⟨α, hα, rfl, rfl, rfl⟩
  refine recordsSeal_retained_of_count (D := 4) (by norm_num) hInG hB
    (fun B' => ∃ α ∈ c.candidates (c.activeAfter n) n, B'.ancestry = {α} ∧
      B'.weight = α.ancestry.ncard ∧ ∀ co ∈ α.ancestry,
        ∃ q ∈ RelRecords c n (cube (latticePoint z) (58 * T)), Sum.inl q ∈ co.ancestry) ?_ ?_
  · rintro B' hB' ⟨x, hx, z0, hz0, hxz0⟩
    have hxz : vecEuclideanNorm (x - z0) ≤ s0 := hxz0
    obtain ⟨α, hα, hcen, hanc, hw⟩ := hgB B' hB'
    refine ⟨α, hα, hanc, hw, fun co hco => ?_⟩
    obtain ⟨hsub, ⟨q, hq⟩, hall⟩ := hCoreData α hα co hco
    obtain ⟨hr, h1, h2, hcl⟩ := hall q hq
    refine ⟨q, ⟨hr, h1, h2, ?_⟩, hq⟩
    obtain ⟨kk, hkk⟩ := UpdateRecords.IsRecord.cluster_nonempty hr.2 (hb q.date)
    refine ⟨kk, hkk, ?_⟩
    have hkα : kk ∈ α.carrier := hsub (hcl hkk)
    have e1 : vecEuclideanNorm (kk - α.center) ≤ uca := by
      have : vecEuclideanNorm (kk - α.center) ≤ α.radius := hkα
      exact this.trans (hCand.1 α hα).2.1
    have e1' : vecEuclideanNorm (α.center - x) ≤ ug := by
      have hxc : vecEuclideanNorm (x - B'.center) ≤ B'.radius := hx
      rw [vecEuclideanNorm_sub_comm, ← hcen]
      exact hxc.trans (hu_all B' hB')
    have e2 : vecEuclideanNorm (z0 - y0) ≤ 2 * B.radius := recordsSeal_norm_le_of_mem hz0 hy0B
    have t1 := norm_sub_triangle kk α.center x
    have t2 := norm_sub_triangle kk x z0
    have t3 := norm_sub_triangle kk z0 y0
    have hBu := hu_all B hB
    have e3 : vecEuclideanNorm (kk - y0) ≤ s0 + 3 * ug + uca := by
      linarith only [t1, t2, t3, e1, e1', e2, hxz, hBu]
    have hk' := recordsSeal_mem_cube_of_near hRw hy0 e3
    exact cube_subset_cube_of_le _ (by linarith only [hs]) hk'
  · intro s hs'
    have hP : ∀ B' ∈ s, ∃ α ∈ c.candidates (c.activeAfter n) n, B'.ancestry = {α} ∧
        B'.weight = α.ancestry.ncard ∧ ∀ co ∈ α.ancestry,
          ∃ q ∈ RelRecords c n (cube (latticePoint z) (58 * T)), Sum.inl q ∈ co.ancestry :=
      fun B' hB' => (hs' hB').2
    let af : GroupBall d → CandBall d := fun B' =>
      if h : ∃ α ∈ c.candidates (c.activeAfter n) n, B'.ancestry = {α} then h.choose
      else ⟨0, 0, 0, ∅⟩
    have haf : ∀ B' (hB' : B' ∈ s), af B' ∈ c.candidates (c.activeAfter n) n ∧
        B'.ancestry = {af B'} ∧ B'.weight = (af B').ancestry.ncard ∧ ∀ co ∈ (af B').ancestry,
          ∃ q ∈ RelRecords c n (cube (latticePoint z) (58 * T)), Sum.inl q ∈ co.ancestry := by
      intro B' hB'
      obtain ⟨α, hα, hanc, hw, hq⟩ := hP B' hB'
      have h : ∃ α ∈ c.candidates (c.activeAfter n) n, B'.ancestry = {α} := ⟨α, hα, hanc⟩
      have hafα : af B' = α := by
        simp only [af, h, ↓reduceDIte]
        have h1 : B'.ancestry = {h.choose} := h.choose_spec.2
        exact (singleton_eq_singleton_iff.mp (hanc.symm.trans h1)).symm
      rw [hafα]
      exact ⟨hα, hanc, hw, hq⟩
    have hinj : Set.InjOn af (↑s) := by
      intro B' hB' B'' hB'' he
      by_contra hne
      have hdis := hInG.2.1 (hs' hB').1 (hs' hB'').1 hne
      simp only [Function.onFun] at hdis
      rw [(haf B' hB').2.1, (haf B'' hB'').2.1, he, disjoint_self] at hdis
      exact singleton_ne_empty _ hdis
    have hsum : ∑ B' ∈ s, B'.weight = ∑ α ∈ s.image af, α.ancestry.ncard := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun B' hB' => (haf B' hB').2.2.1
    let fin : CandBall d → Finset (CoreBall d) := fun α =>
      if h : α.ancestry.Finite then h.toFinset else ∅
    have hfinα : ∀ α ∈ s.image af, (fin α : Set (CoreBall d)) = α.ancestry ∧
        (fin α).card = α.ancestry.ncard := by
      intro α hα
      obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hα
      have hh := hfinanc _ (haf B' hB').1
      simp only [fin, hh, ↓reduceDIte]
      exact ⟨hh.coe_toFinset, (ncard_eq_toFinset_card _ hh).symm⟩
    rw [hsum, Finset.sum_congr rfl fun α hα => (hfinα α hα).2.symm]
    have hdisjα : ∀ α ∈ s.image af, ∀ α' ∈ s.image af, α ≠ α' → Disjoint (fin α) (fin α') := by
      intro α hα α' hα' hne
      obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hα
      obtain ⟨B'', hB'', rfl⟩ := Finset.mem_image.mp hα'
      rw [← Finset.disjoint_coe, (hfinα _ hα).1, (hfinα _ hα').1]
      exact hCand.2.1 (haf B' hB').1 (haf B'' hB'').1 hne
    rw [← Finset.card_biUnion hdisjα]
    let g : CoreBall d → Record d := fun co =>
      if h : ∃ q ∈ RelRecords c n (cube (latticePoint z) (58 * T)), Sum.inl q ∈ co.ancestry
      then h.choose else ⟨0, ∅⟩
    have hcore : ∀ co ∈ (s.image af).biUnion fin, co ∈ c.cores (c.activeAfter n) n ∧
        ∃ q ∈ RelRecords c n (cube (latticePoint z) (58 * T)), Sum.inl q ∈ co.ancestry := by
      intro co hco
      obtain ⟨α, hα, hcoα⟩ := Finset.mem_biUnion.mp hco
      have hcoα' : co ∈ α.ancestry := by
        rw [← (hfinα α hα).1]; exact hcoα
      obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hα
      exact ⟨hcores _ (haf B' hB').1 co hcoα', (haf B' hB').2.2.2 co hcoα'⟩
    have hgs : ∀ co (hco : co ∈ (s.image af).biUnion fin), g co = (hcore co hco).2.choose := by
      intro co hco
      simp only [g, (hcore co hco).2, ↓reduceDIte]
    have hcardle : ((s.image af).biUnion fin).card ≤ hfin.toFinset.card := by
      refine Finset.card_le_card_of_injOn g (fun co hco => ?_) ?_
      · rw [hgs co hco]
        exact hfin.mem_toFinset.mpr (hcore co hco).2.choose_spec.1
      · intro co hco co' hco' he
        by_contra hne
        have hq : (hcore co hco).2.choose = (hcore co' hco').2.choose := by
          rw [← hgs co hco, ← hgs co' hco']; exact he
        exact Set.disjoint_left.mp (hcodisj co (hcore co hco).1 co' (hcore co' hco').1 hne)
          (hcore co hco).2.choose_spec.2 (hq ▸ (hcore co' hco').2.choose_spec.2)
    calc _ ≤ hfin.toFinset.card := hcardle
      _ = (RelRecords c n (cube (latticePoint z) (58 * T))).ncard :=
        (ncard_eq_toFinset_card _ hfin).symm
      _ ≤ _ := hcard.trans hNW0

end IsotropicDrift.Construction.RecordsSeal

end
