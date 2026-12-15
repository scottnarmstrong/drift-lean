/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Probability.ContactGeometry
import IsotropicDrift.Proofs.Merge.Retained
import IsotropicDrift.Proofs.Merge.Repair
import IsotropicDrift.Proofs.Repair.AbsorptionInputs
import IsotropicDrift.Proofs.Repair.RecordInputs
import IsotropicDrift.Proofs.Repair.InputScales

/-! # The finite ancestry of an admitted contact group (Section 14) -/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem finite_positive_tags_of_rounds {ι : Type*} {D : ℝ} {W : ℕ}
    {F : Set (MBall d ι)} (hF : ∀ B ∈ F, 1 ≤ B.weight ∧ B.ancestry.Finite) (k : ℕ) :
    ∀ B ∈ mergeRoundsFn D W F k, 1 ≤ B.weight ∧ B.ancestry.Finite := by
  induction k with
  | zero => exact hF
  | succ k ih =>
      rintro M ⟨B, hB, hcap, hM⟩
      let S := joinComponent D (mergeRoundsFn D W F k) B
      have hpos (C : MBall d ι) (hC : C ∈ S) : 1 ≤ C.weight := (ih C (joinComponent_subset hB hC)).1
      have hf := finite_of_encard_le_coe (encard_le_of_not_overCap hpos hcap)
      obtain ⟨_, hw, ha⟩ := mergeRound_seed_data hf hM
      have hl := weight_add_ncard_sub_one_le_sum hf hpos (A := B) mem_joinComponent_self
      rw [← hw] at hl
      exact ⟨(ih B hB).1.trans (le_trans (Nat.le_add_right _ _) hl),
        ha.symm ▸ hf.biUnion (fun C hC => (ih C (joinComponent_subset hB hC)).2)⟩

private theorem finite_core_tags (c : RepairCtx d) (n i : ℕ) (A : Set (Record d)) :
    ∀ B ∈ c.coresAfter A n i, B.ancestry.Finite := by
  induction i with
  | zero =>
      intro B hB
      exact (finite_positive_tags_of_rounds (fun C hC => by
        obtain ⟨q, _, _, _, _, _, _, rfl⟩ := hC
        exact ⟨le_rfl, finite_singleton (Sum.inl q)⟩) _ B hB).2
  | succ i ih =>
      intro B hB
      have hm : B ∈ mergeOutput 6 (c.p.capW1 n)
          ((fun C : CoreBall d => ({ C with weight := 1 } : CoreBall d)) '' c.coresAfter A n i ∪
            {b | ∃ β ∈ (c.st n).labels, β.generation = max 9 (n - 3) + i ∧ b = RepairCtx.labelBall β}) :=
        hB.1
      refine (finite_positive_tags_of_rounds (fun C hC => ?_) _ B hm).2
      rcases hC with ⟨C, hC, rfl⟩ | ⟨β, _, _, rfl⟩
      · exact ⟨le_rfl, ih C hC⟩
      · exact ⟨le_rfl, finite_singleton (Sum.inr β)⟩

private theorem groupCores_finite {c : RepairCtx d} {n : ℕ} {γ : GroupBall d}
    (hγ : γ ∈ c.admitted n) : (groupCores γ).Finite := by
  let A := c.activeAfter n
  have hg : γ ∈ c.groups A n := hγ.2.1
  have hF (B : GroupBall d) (hB : B ∈ c.groupInputs A n) : 1 ≤ B.weight ∧ B.ancestry.Finite := by
    obtain ⟨_, ξ, hξ, ⟨co, hco, _⟩, _, rfl⟩ := hB
    exact ⟨Nat.succ_le_iff.mpr ((ncard_pos (candidate_cores_finite c A n ξ hξ)).mpr ⟨co, hco⟩),
      finite_singleton ξ⟩
  have hfin := (finite_positive_tags_of_rounds hF _ γ hg).2
  have hc := (contactGroup_candidate_data (c := c) (n := n) hγ).1
  exact hfin.biUnion (fun ξ hξ => candidate_cores_finite c A n ξ (hc ξ hξ).1)

private theorem active_record {c : RepairCtx d} {q : Record d} {n : ℕ} (hq : q ∈ c.activeAfter n) :
    c.IsRecord q := by
  induction n with
  | zero => exact hq.2
  | succ n ih =>
      rcases hq with hq | hq
      · exact hq.2
      · exact ih hq.1

private theorem record_core_input {c : RepairCtx d} {n i : ℕ} {co : CoreBall d}
    (hco : co ∈ c.coresAfter (c.activeAfter n) n i) {q : Record d} (hq : Sum.inl q ∈ co.ancestry) :
    q ∈ c.activeAfter n ∧ n + 1 ≤ q.date + 9 ∧ q.date + 5 ≤ n + 1 := by
  induction i generalizing co with
  | zero =>
      have hm : co ∈ mergeOutput 6 (c.p.capW0 n) (c.coreInputs (c.activeAfter n) n) := hco
      obtain ⟨B, hB, htag⟩ := mergeRoundsFn_tag _ hm hq
      obtain ⟨q', hq', h₁, h₂, _, _, _, rfl⟩ := hB
      have he : q = q' := Sum.inl.inj (mem_singleton_iff.mp htag)
      exact he ▸ ⟨hq', h₁, h₂⟩
  | succ i ih =>
      have hm : co ∈ mergeOutput 6 (c.p.capW1 n)
          ((fun B : CoreBall d => ({ B with weight := 1 } : CoreBall d)) '' c.coresAfter (c.activeAfter n) n i ∪
            {b | ∃ β ∈ (c.st n).labels, β.generation = max 9 (n - 3) + i ∧ b = RepairCtx.labelBall β}) :=
        hco.1
      obtain ⟨B, hB, htag⟩ := mergeRoundsFn_tag _ hm hq
      rcases hB with ⟨B, hB, rfl⟩ | ⟨β, _, _, rfl⟩
      · exact ih hB htag
      · change Sum.inl q ∈ ({Sum.inr β} : Set (Record d ⊕ Label d)) at htag
        have he : Sum.inl q = (Sum.inr β : Record d ⊕ Label d) := mem_singleton_iff.mp htag
        cases he

private theorem core_has_record {c : RepairCtx d} {n i : ℕ} {co : CoreBall d}
    (hco : co ∈ c.coresAfter (c.activeAfter n) n i) : ∃ q : Record d, Sum.inl q ∈ co.ancestry := by
  cases i with
  | zero =>
      have hm : co ∈ mergeOutput 6 (c.p.capW0 n) (c.coreInputs (c.activeAfter n) n) := hco
      have hne (k : ℕ) (B : CoreBall d)
          (hB : B ∈ mergeRoundsFn 6 (c.p.capW0 n) (c.coreInputs (c.activeAfter n) n) k) :
          ∃ q : Record d, Sum.inl q ∈ B.ancestry := by
        induction k generalizing B with
        | zero =>
            obtain ⟨q, _, _, _, _, _, _, rfl⟩ := hB
            exact ⟨q, mem_singleton _⟩
        | succ k ih =>
            obtain ⟨C, hC, _, hB⟩ := hB
            rcases hB with ⟨_, rfl⟩ | ⟨_, hM⟩
            · exact ih _ hC
            · obtain ⟨q, hq⟩ := ih C hC
              exact ⟨q, hM.2.2.symm ▸ mem_iUnion₂.mpr ⟨C, mem_joinComponent_self, hq⟩⟩
      exact hne _ co hm
  | succ i => exact hco.2

private theorem core_ancestry_disjoint (c : RepairCtx d) (hd : 0 < d) {n : ℕ}
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels) :
    (c.cores (c.activeAfter n) n).PairwiseDisjoint MBall.ancestry := by
  let L := 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n
  let u := max (2.3 * c.aRad (n + 1 - 5)) L
  have hu : 0 ≤ u := (by unfold L ScaleParameters.r; positivity : 0 ≤ L).trans (le_max_right _ _)
  have hc := coreInputs_isMergeInput c hd n (u := u) (le_max_left _ _) c.aRad_mono
  exact (coresAfter_input_and_absorption c n hu hc hH (le_max_right _ _) _).1.2.1

/-- An admitted group has finitely many ancestry records. The record count bounds the core
count, and the records lie in the five dates beginning nine steps before admission. -/
theorem contactGroup_records {c : RepairCtx d} {n : ℕ} {γ : GroupBall d}
    (hd : 0 < d) (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hγ : γ ∈ c.admitted n) :
    (groupRecords γ).Finite ∧ (groupCores γ).ncard ≤ (groupRecords γ).ncard ∧
      ∀ q ∈ groupRecords γ, c.IsRecord q ∧ n + 1 ≤ q.date + 9 ∧ q.date + 5 ≤ n + 1 := by
  classical
  have hcore := (contactGroup_candidate_data (c := c) (n := n) hγ).2.1
  have hCoFin := groupCores_finite (c := c) (n := n) hγ
  have hByCore (co : CoreBall d) (hco : co ∈ groupCores γ) :
      {q : Record d | Sum.inl q ∈ co.ancestry}.Finite :=
    (finite_core_tags c n _ (c.activeAfter n) co (hcore co hco)).preimage Sum.inl_injective.injOn
  have hfin : (groupRecords γ).Finite := by
    rw [show groupRecords γ = ⋃ co ∈ groupCores γ, {q : Record d | Sum.inl q ∈ co.ancestry}
      by
        ext q
        rw [mem_iUnion₂]
        exact ⟨fun ⟨a, ha, hq⟩ => ⟨a, ha, hq⟩, fun ⟨a, ha, hq⟩ => ⟨a, ha, hq⟩⟩]
    exact hCoFin.biUnion hByCore
  refine ⟨hfin, ?_, ?_⟩
  · have hor (co : CoreBall d) (hco : co ∈ groupCores γ) := core_has_record (hcore co hco)
    let inst : Nonempty (Record d) := ⟨⟨0, ∅⟩⟩
    choose! f hf using hor
    refine ncard_le_ncard_of_injOn f (fun co hco => ⟨co, hco, hf co hco⟩) ?_ hfin
    intro co hco co' hco' he
    by_contra hne
    have hdis := core_ancestry_disjoint c hd hH (hcore co hco) (hcore co' hco') hne
    exact disjoint_left.mp hdis (hf co hco) (he ▸ hf co' hco')
  · rintro q ⟨co, hco, hq⟩
    obtain ⟨ha, he, hl⟩ := record_core_input (hcore co hco) hq
    exact ⟨active_record ha, he, hl⟩

end IsotropicDrift.Construction
