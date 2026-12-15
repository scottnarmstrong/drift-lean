/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.RecordsSeal.NoRejectionCore
import IsotropicDrift.Proofs.RecordsSeal.RecordCount
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.RecordsSeal.Geom
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.InductionStep.EventsLocal

/-!
# `p.records`, step 3: no rejection in the merge of records (Section 13)

An input ball `B̄_{2.3 r'_q}(y_q)` of the first core merge that meets `Y = z + 40T□₀` is retained:
the inputs within the discard distance have raw clusters meeting `z + 58T□₀`, and the records of
the window with such clusters are fewer than `5 N_{t+3} < W₀`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- The ball of a record input contains the raw cluster of the record. -/
theorem recordsSeal_coreInput_cluster {c : RepairCtx d} {A : Set (Record d)} {n : ℕ}
    {B : CoreBall d} (hB : B ∈ c.coreInputs A n) :
    ∃ q ∈ A, B.ancestry = {Sum.inl q} ∧ B.weight = 1 ∧ n + 1 ≤ q.date + 9 ∧
      q.date + 5 ≤ n + 1 ∧ c.cluster q ⊆ B.carrier := by
  obtain ⟨q, hq, h1, h2, y, r, hr, rfl⟩ := hB
  refine ⟨q, hq, rfl, rfl, h1, h2, fun x hx => ?_⟩
  have hx' : vecEuclideanNorm (x - y) ≤ r := hr.1 hx
  have hr0 : 0 ≤ r := (vecEuclideanNorm_nonneg _).trans hx'
  change vecEuclideanNorm (x - y) ≤ 2.3 * r
  linarith only [hx', hr0]

/-- **No rejection, records** (Section 13): an input ball of the merge of records meeting
`z + 40T□₀` is retained in a ball containing its ancestry. -/
theorem recordsSeal_coreInputs_retained (c : RepairCtx d) {A : Set (Record d)} {n : ℕ}
    {z : Fin d → ℤ} {T u₀ : ℝ} {N : ℕ} (hT : 0 < T) (hn : 8 ≤ n)
    (hb : ∀ h, 0 < c.bRad h) (hA : ∀ q ∈ A, c.IsRecord q)
    (hIn : IsMergeInput u₀ (c.coreInputs A n))
    (hs : (c.p.capW0 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW0 n * u₀ + 4 * u₀ < T / 2)
    (hNW : 5 * (N - 1) ≤ c.p.capW0 n)
    (hcap : ∀ h, n ≤ h + 8 → h + 5 ≤ n + 1 → c.p.S.capN (h + 8) ≤ N)
    (hcnt : ∀ h, h ≤ n → n ≤ h + 8 →
      {S | c.IsRawSites h S ∧
        (c.clusterSet h S ∩ cube (latticePoint z) (58 * T)).Nonempty}.encard <
          c.p.S.capN (h + 8))
    {B : CoreBall d} (hB : B ∈ c.coreInputs A n)
    (hmeet : (B.carrier ∩ cube (latticePoint z) (40 * T)).Nonempty) :
    ∃ M ∈ mergeOutput 6 (c.p.capW0 n) (c.coreInputs A n),
      B.carrier ⊆ M.carrier ∧ B.ancestry ⊆ M.ancestry := by
  classical
  obtain ⟨y0, hy0B, hy0⟩ := hmeet
  obtain ⟨hfin, hcard⟩ := recordsSeal_relRecords_ncard_le c (E := cube (latticePoint z) (58 * T))
    hn hcap hcnt
  have hu₀ : ∀ B' ∈ c.coreInputs A n, B'.radius ≤ u₀ := fun B' hB' => (hIn.1 B' hB').2.1
  refine recordsSeal_retained_of_count (by norm_num) hIn hB
    (fun B' => ∃ q ∈ RelRecords c n (cube (latticePoint z) (58 * T)),
      B'.ancestry = {Sum.inl q} ∧ B'.weight = 1) ?_ ?_
  · rintro B' hB' ⟨x, hx, z0, hz0, hxz⟩
    obtain ⟨q, hqA, hanc, hw, h1, h2, hcl⟩ := recordsSeal_coreInput_cluster hB'
    obtain ⟨k, hk⟩ := UpdateRecords.IsRecord.cluster_nonempty (hA q hqA) (hb q.date)
    refine ⟨q, ⟨⟨rfl, hA q hqA⟩, h1, h2, k, hk, ?_⟩, hanc, hw⟩
    have hkB' : k ∈ B'.carrier := hcl hk
    have e1 := recordsSeal_norm_le_of_mem hkB' hx
    have e2 := recordsSeal_norm_le_of_mem hz0 hy0B
    have e3 : vecEuclideanNorm (k - y0) ≤ 4 * u₀ + (c.p.capW0 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW0 n * u₀ := by
      have t1 := norm_sub_triangle k x y0
      have t2 := norm_sub_triangle x z0 y0
      have := hu₀ B' hB'
      have := hu₀ B hB
      have hB'r : 0 ≤ B'.radius := (hIn.1 B' hB').1
      have hBr : 0 ≤ B.radius := (hIn.1 B hB).1
      have hxB' : x ∈ closedEBall B'.center B'.radius := hx
      have hz0B : z0 ∈ closedEBall B.center B.radius := hz0
      have hy0B' : y0 ∈ closedEBall B.center B.radius := hy0B
      have e1' : vecEuclideanNorm (k - x) ≤ 2 * B'.radius := recordsSeal_norm_le_of_mem hkB' hxB'
      have e2' : vecEuclideanNorm (z0 - y0) ≤ 2 * B.radius := recordsSeal_norm_le_of_mem hz0B hy0B'
      linarith only [t1, t2, e1', e2', hxz, hu₀ B' hB', hu₀ B hB]
    have hk' := recordsSeal_mem_cube_of_near (by linarith only [hT]) hy0 e3
    refine cube_subset_cube_of_le _ ?_ hk'
    set s0 := (c.p.capW0 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW0 n * u₀ with hs0
    linarith only [hs, hT]
  · intro s hs'
    have hw : ∀ B' ∈ s, B'.weight = 1 := fun B' hB' => (hs' hB').2.choose_spec.2.2
    rw [Finset.sum_congr rfl hw, Finset.sum_const, smul_eq_mul, mul_one]
    let f : CoreBall d → Record d := fun B' =>
      if h : ∃ q, B'.ancestry = {Sum.inl q} then h.choose else ⟨0, ∅⟩
    have hf : ∀ B' ∈ s, f B' ∈ RelRecords c n (cube (latticePoint z) (58 * T)) ∧
        B'.ancestry = {Sum.inl (f B')} := by
      intro B' hB'
      obtain ⟨q, hq, hanc, -⟩ := (hs' hB').2
      have h : ∃ q, B'.ancestry = {Sum.inl q} := ⟨q, hanc⟩
      have hfq : f B' = q := by
        have h1 : B'.ancestry = {Sum.inl h.choose} := h.choose_spec
        simp only [f, h, ↓reduceDIte]
        exact (Sum.inl.inj (singleton_eq_singleton_iff.mp (hanc.symm.trans h1))).symm
      rw [hfq]
      exact ⟨hq, hanc⟩
    have hcardle : s.card ≤ hfin.toFinset.card := by
      refine Finset.card_le_card_of_injOn f (fun B' hB' => ?_) ?_
      · exact hfin.mem_toFinset.mpr (hf B' hB').1
      · intro B' hB' B'' hB'' he
        have h1 := (hf B' hB').2
        have h2 := (hf B'' hB'').2
        have : B'.ancestry = B''.ancestry := by
          rw [h1, h2]
          rw [he]
        by_contra hne
        have hdis := hIn.2.1 (hs' hB').1 (hs' hB'').1 hne
        simp only [Function.onFun] at hdis
        rw [this, disjoint_self] at hdis
        have hne' := (hIn.1 B'' (hs' hB'').1).2.2.2
        exact hne'.ne_empty hdis
    calc s.card ≤ hfin.toFinset.card := hcardle
      _ = (RelRecords c n (cube (latticePoint z) (58 * T))).ncard := (ncard_eq_toFinset_card _ hfin).symm
      _ ≤ _ := hcard.trans hNW

end IsotropicDrift.Construction.RecordsSeal

end
