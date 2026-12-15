/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.RecordsSeal.NoRejAbsorb
import IsotropicDrift.Proofs.RecordsSeal.NoRejectionCore
import IsotropicDrift.Proofs.RecordsSeal.NoRejRecords
import IsotropicDrift.Proofs.RecordsSeal.Geom
import IsotropicDrift.Proofs.RecordsSeal.RecordCount
import IsotropicDrift.Proofs.InductionStep.EventsLocal
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.UpdateRecords.Records

/-!
# `p.records`, step 3: no rejection in the merge of candidates (Section 13)

An input ball of the merge of candidates, concentric with a core, meeting a cube about `z` is
retained: the inputs within the discard distance are balls of cores carrying records of the window
whose raw clusters meet `z + 58T□₀`; distinct cores have disjoint ancestries.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- **No rejection, candidates** (Section 13). -/
theorem recordsSeal_candInputs_retained (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ}
    {uc um T Rw : ℝ} {N : ℕ} (hn : 8 ≤ n) (hRw : 0 < Rw) (hD : 1 ≤ c.p.K.rSep)
    (hb : ∀ h, 0 < c.bRad h)
    (hInC : IsMergeInput uc (c.candInputs (c.activeAfter n) n))
    (hCores : IsMergeInput um (c.cores (c.activeAfter n) n))
    (hrec : ∀ co ∈ c.cores (c.activeAfter n) n, (∃ q, Sum.inl q ∈ co.ancestry) ∧
      ∀ q, Sum.inl q ∈ co.ancestry → q ∈ c.recordsOfDate q.date ∧ n + 1 ≤ q.date + 9 ∧
        q.date + 5 ≤ n + 1 ∧ c.cluster q ⊆ co.carrier)
    (hs : Rw + 2 * ((c.p.capW0 n : ℝ) ^ 2 * (4 * c.p.K.rSep + 4) ^ c.p.capW0 n * uc +
      3 * uc + um) ≤ 58 * T)
    (hNW0 : 5 * (N - 1) ≤ c.p.capW0 n)
    (hcap : ∀ h, n ≤ h + 8 → h + 5 ≤ n + 1 → c.p.S.capN (h + 8) ≤ N)
    (hcnt : ∀ h, h ≤ n → n ≤ h + 8 →
      {S | c.IsRawSites h S ∧
        (c.clusterSet h S ∩ cube (latticePoint z) (58 * T)).Nonempty}.encard <
          c.p.S.capN (h + 8))
    {B : CandBall d} (hB : B ∈ c.candInputs (c.activeAfter n) n)
    (hmeet : (B.carrier ∩ cube (latticePoint z) Rw).Nonempty) :
    ∃ M ∈ c.candidates (c.activeAfter n) n, B.carrier ⊆ M.carrier ∧ B.ancestry ⊆ M.ancestry := by
  classical
  set s0 : ℝ := (c.p.capW0 n : ℝ) ^ 2 * (4 * c.p.K.rSep + 4) ^ c.p.capW0 n * uc with hs0
  obtain ⟨y0, hy0B, hy0⟩ := hmeet
  obtain ⟨hfin, hcard⟩ := recordsSeal_relRecords_ncard_le c (E := cube (latticePoint z) (58 * T))
    hn hcap hcnt
  have hu_all : ∀ B' ∈ c.candInputs (c.activeAfter n) n, B'.radius ≤ uc :=
    fun B' hB' => (hInC.1 B' hB').2.1
  have hcB : ∀ B' ∈ c.candInputs (c.activeAfter n) n, ∃ co ∈ c.cores (c.activeAfter n) n,
      B'.center = co.center ∧ B'.ancestry = {co} ∧ B'.weight = 1 := by
    rintro B' ⟨co, hco, rfl⟩
    exact ⟨co, hco, rfl, rfl, rfl⟩
  refine recordsSeal_retained_of_count (D := c.p.K.rSep) hD hInC hB
    (fun B' => ∃ co ∈ c.cores (c.activeAfter n) n, B'.ancestry = {co} ∧ B'.weight = 1 ∧
      ∃ q ∈ RelRecords c n (cube (latticePoint z) (58 * T)), Sum.inl q ∈ co.ancestry) ?_ ?_
  · rintro B' hB' ⟨x, hx, z0, hz0, hxz0⟩
    have hxz : vecEuclideanNorm (x - z0) ≤ s0 := hxz0
    obtain ⟨co, hco, hcen, hanc, hw⟩ := hcB B' hB'
    obtain ⟨⟨q, hq⟩, hall⟩ := hrec co hco
    obtain ⟨hr, h1, h2, hcl⟩ := hall q hq
    refine ⟨co, hco, hanc, hw, q, ⟨hr, h1, h2, ?_⟩, hq⟩
    obtain ⟨kk, hkk⟩ := UpdateRecords.IsRecord.cluster_nonempty hr.2 (hb q.date)
    refine ⟨kk, hkk, ?_⟩
    have hkc : kk ∈ co.carrier := hcl hkk
    have e1 : vecEuclideanNorm (kk - co.center) ≤ um := by
      have : vecEuclideanNorm (kk - co.center) ≤ co.radius := hkc
      exact this.trans (hCores.1 co hco).2.1
    have e1' : vecEuclideanNorm (co.center - x) ≤ uc := by
      have hxc : vecEuclideanNorm (x - B'.center) ≤ B'.radius := hx
      rw [vecEuclideanNorm_sub_comm, ← hcen]
      exact hxc.trans (hu_all B' hB')
    have e2 : vecEuclideanNorm (z0 - y0) ≤ 2 * B.radius := recordsSeal_norm_le_of_mem hz0 hy0B
    have t1 := norm_sub_triangle kk co.center x
    have t2 := norm_sub_triangle kk x z0
    have t3 := norm_sub_triangle kk z0 y0
    have hBu := hu_all B hB
    have e3 : vecEuclideanNorm (kk - y0) ≤ s0 + 3 * uc + um := by
      linarith only [t1, t2, t3, e1, e1', e2, hxz, hBu]
    have hk' := recordsSeal_mem_cube_of_near hRw hy0 e3
    exact cube_subset_cube_of_le _ (by linarith only [hs]) hk'
  · intro s hs'
    have hw : ∀ B' ∈ s, B'.weight = 1 := fun B' hB' => by
      obtain ⟨co, -, -, hw, -⟩ := (hs' hB').2
      exact hw
    rw [Finset.sum_congr rfl hw, Finset.sum_const, smul_eq_mul, mul_one]
    let g : CandBall d → Record d := fun B' =>
      if h : ∃ q ∈ RelRecords c n (cube (latticePoint z) (58 * T)), ∃ co ∈ c.cores (c.activeAfter n) n,
          B'.ancestry = {co} ∧ Sum.inl q ∈ co.ancestry then h.choose else ⟨0, ∅⟩
    have hg : ∀ B' ∈ s, ∃ q ∈ RelRecords c n (cube (latticePoint z) (58 * T)),
        ∃ co ∈ c.cores (c.activeAfter n) n, B'.ancestry = {co} ∧ Sum.inl q ∈ co.ancestry := by
      intro B' hB'
      obtain ⟨co, hco, hanc, -, q, hq, hqco⟩ := (hs' hB').2
      exact ⟨q, hq, co, hco, hanc, hqco⟩
    have hgs : ∀ B' (hB' : B' ∈ s), g B' = (hg B' hB').choose := by
      intro B' hB'
      simp only [g, hg B' hB', ↓reduceDIte]
    have hcardle : s.card ≤ hfin.toFinset.card := by
      refine Finset.card_le_card_of_injOn g (fun B' hB' => ?_) ?_
      · rw [hgs B' hB']
        exact hfin.mem_toFinset.mpr (hg B' hB').choose_spec.1
      · intro B' hB' B'' hB'' he
        have he' : (hg B' hB').choose = (hg B'' hB'').choose := by
          rw [← hgs B' hB', ← hgs B'' hB'']; exact he
        obtain ⟨-, co', hco', hanc', hq'⟩ := (hg B' hB').choose_spec
        obtain ⟨-, co'', hco'', hanc'', hq''⟩ := (hg B'' hB'').choose_spec
        rw [he'] at hq'
        have hcc : co' = co'' := by
          by_contra hne
          exact Set.disjoint_left.mp (hCores.2.1 hco' hco'' hne) hq' hq''
        by_contra hne
        have hdis := hInC.2.1 (hs' hB').1 (hs' hB'').1 hne
        simp only [Function.onFun] at hdis
        rw [hanc', hanc'', hcc, disjoint_self] at hdis
        exact singleton_ne_empty _ hdis
    calc s.card ≤ hfin.toFinset.card := hcardle
      _ = (RelRecords c n (cube (latticePoint z) (58 * T))).ncard :=
        (ncard_eq_toFinset_card _ hfin).symm
      _ ≤ _ := hcard.trans hNW0

end IsotropicDrift.Construction.RecordsSeal

end
