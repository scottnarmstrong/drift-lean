/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.RecordsSeal.NoRejRecords
import IsotropicDrift.Proofs.RepairConseq.Ancestry
import IsotropicDrift.Proofs.RepairConseq.MergeAncestry
import IsotropicDrift.Proofs.Repair.AbsorptionInputs
import IsotropicDrift.Proofs.Merge.Rounds

/-!
# `p.records`, step 3: the balls of the absorption rounds carry records (Section 13)

Every ball after any number of absorption rounds has a record in its ancestry, and every record in
its ancestry has a raw cluster of the window inside it. (The proof of `core_record` runs through
all the rounds; here the statement is kept for each round.)
-/

public section

open Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- The data of the balls of the `j`-th absorption round (Section 13). -/
theorem recordsSeal_coresAfter_inv (c : RepairCtx d) {n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hA : ∀ q ∈ c.activeAfter n, c.IsRecord q)
    (hIn : IsMergeInput u (c.coreInputs (c.activeAfter n) n))
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hLabel : 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n ≤ u)
    (j : ℕ) {b : CoreBall d} (hb : b ∈ c.coresAfter (c.activeAfter n) n j) :
    (∃ q, Sum.inl q ∈ b.ancestry) ∧ ∀ q, Sum.inl q ∈ b.ancestry →
      q ∈ c.recordsOfDate q.date ∧ n + 1 ≤ q.date + 9 ∧ q.date + 5 ≤ n + 1 ∧
        c.cluster q ⊆ b.carrier := by
  have hD : (1 : ℝ) ≤ 6 := by norm_num
  induction j generalizing b with
  | zero =>
    have hM := (mergeRoundsFn_input (W := c.p.capW0 n) hD hIn _).1.1 b hb
    refine ⟨?_, fun q hq => ?_⟩
    · obtain ⟨a, ha⟩ := hM.2.2.2
      obtain ⟨B, hB, haB, -⟩ := mergeOutput_ancestral_ball hD hIn hb ha
      obtain ⟨q, -, hanc, -⟩ := recordsSeal_coreInput_cluster hB
      rw [hanc] at haB
      exact ⟨q, by rw [mem_singleton_iff.mp haB] at ha; exact ha⟩
    · obtain ⟨B, hB, hqB, hsub⟩ := mergeOutput_ancestral_ball hD hIn hb hq
      obtain ⟨q', hq', hanc, -, h1, h2, hcl⟩ := recordsSeal_coreInput_cluster hB
      rw [hanc] at hqB
      have hqq : q = q' := Sum.inl.inj (mem_singleton_iff.mp hqB)
      subst hqq
      exact ⟨⟨rfl, hA q hq'⟩, h1, h2, hcl.trans hsub⟩
  | succ j ih =>
    have hin := (coresAfter_input_and_absorption c n hu hIn hH hLabel j).2
    obtain ⟨hbm, hrec⟩ : b ∈ mergeOutput 6 (c.p.capW1 n) _ ∧ ∃ q, Sum.inl q ∈ b.ancestry := hb
    refine ⟨hrec, fun q hq => ?_⟩
    obtain ⟨B, hB, hqB, hsub⟩ := mergeOutput_ancestral_ball hD hin hbm hq
    rcases hB with ⟨b', hb', rfl⟩ | ⟨β, _, _, rfl⟩
    · obtain ⟨hr, h1, h2, hcl⟩ := (ih hb').2 q hqB
      exact ⟨hr, h1, h2, hcl.trans hsub⟩
    · have : Sum.inl q = (Sum.inr β : Record d ⊕ Label d) :=
        mem_singleton_iff.mp (show Sum.inl q ∈ ({Sum.inr β} : Set (Record d ⊕ Label d)) from hqB)
      cases this

end IsotropicDrift.Construction.RecordsSeal

end
