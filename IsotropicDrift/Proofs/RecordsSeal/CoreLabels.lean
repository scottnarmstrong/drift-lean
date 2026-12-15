/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Proofs.RecordsSeal.MergeData
import IsotropicDrift.Proofs.RecordsSeal.NoRejAbsorb
import IsotropicDrift.Proofs.RecordsSeal.CoreInvariant
import IsotropicDrift.Proofs.RecordsSeal.NoRejRecords
import IsotropicDrift.Proofs.Repair.AbsorptionInputs
import IsotropicDrift.Proofs.RepairConseq.MergeAncestry
import IsotropicDrift.Proofs.Merge.Isolation
import IsotropicDrift.Proofs.Merge.Rounds

/-!
# `p.records`, step 7: the growth of a core through the absorption rounds (Section 13)

The tags of the labels in the ancestry of a ball of round `j` have generation below
`max(9, n-3) + j` and their balls lie in it. A ball of round `i + 1` with no label of the generation
of round `i` in its ancestry is a ball of round `i` (the current balls are isolated, and a component
of balls joined only through current balls is a single ball). Hence a core whose ball after round
`j + 1` is smaller contains the ball of a label of a later generation.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- **Rounds of a merge**: a retained ball of any round with no tag of the label inputs in its
ancestry is a current ball, if the current balls are isolated (Section 13). -/
theorem recordsSeal_round_unmerged {ι : Type*} {D : ℝ} {W : ℕ} {Fc Fl : Set (MBall d ι)}
    (τ : ι → Prop) (hiso : IsIsolated D Fc) (hFl : ∀ B ∈ Fl, ∃ a ∈ B.ancestry, τ a) (r : ℕ) :
    ∀ M ∈ mergeRoundsFn D W (Fc ∪ Fl) r, (∀ a ∈ M.ancestry, ¬ τ a) → M ∈ Fc := by
  induction r with
  | zero =>
    intro M hM hno
    rcases hM with hM | hM
    · exact hM
    · obtain ⟨a, ha, hτ⟩ := hFl M hM
      exact absurd hτ (hno a ha)
  | succ r ih =>
    intro M hM hno
    obtain ⟨B, hB, hcap, hcase⟩ := hM
    rcases hcase with ⟨-, rfl⟩ | ⟨hnt, hmerged⟩
    · exact ih _ hB hno
    · exfalso
      have hcomp : ∀ B' ∈ joinComponent D (mergeRoundsFn D W (Fc ∪ Fl) r) B, B' ∈ Fc := by
        intro B' hB'
        refine ih B' (joinComponent_subset hB hB') fun a ha hτ => ?_
        apply hno a _ hτ
        rw [hmerged.2.2]
        exact mem_iUnion₂.mpr ⟨B', hB', ha⟩
      have hBFc : B ∈ Fc := hcomp B Relation.ReflTransGen.refl
      have key : ∀ B', Relation.ReflTransGen
          (fun a b => b ∈ mergeRoundsFn D W (Fc ∪ Fl) r ∧ IsJoined D a b) B B' → B' = B := by
        intro B' h
        induction h with
        | refl => rfl
        | @tail b c hab hbc ih =>
          rw [ih] at hbc
          by_contra hne
          have hcc : c ∈ joinComponent D (mergeRoundsFn D W (Fc ∪ Fl) r) B :=
            Relation.ReflTransGen.tail hab (by rw [ih]; exact hbc)
          exact hiso hBFc (hcomp c hcc) (Ne.symm hne) hbc.2
      have hsingle : joinComponent D (mergeRoundsFn D W (Fc ∪ Fl) r) B = {B} := by
        ext B'
        exact ⟨fun hB' => mem_singleton_iff.mpr (key B' hB'), fun hB' => by
          rw [mem_singleton_iff.mp hB']; exact Relation.ReflTransGen.refl⟩
      exact hnt.ne_singleton hsingle

section Cores

variable {c : RepairCtx d} {n : ℕ} {z : Fin d → ℤ} {u T : ℝ} {N : ℕ}

/-- The tags of labels in the ancestry of a ball of round `j` (Section 13). -/
theorem recordsSeal_coresAfter_labels (H : MergeData c n z u T N) (j : ℕ)
    {b : CoreBall d} (hb : b ∈ c.coresAfter (c.activeAfter n) n j) {β : Label d}
    (hβ : Sum.inr β ∈ b.ancestry) :
    β ∈ (c.st n).labels ∧ β.generation < max 9 (n - 3) + j ∧
      (RepairCtx.labelBall β).carrier ⊆ b.carrier := by
  have hD : (1 : ℝ) ≤ 6 := by norm_num
  induction j generalizing b with
  | zero =>
    obtain ⟨B, hB, hβB, -⟩ := mergeOutput_ancestral_ball hD H.hIn hb hβ
    obtain ⟨q, -, hanc, -⟩ := recordsSeal_coreInput_cluster hB
    rw [hanc] at hβB
    cases mem_singleton_iff.mp hβB
  | succ j ih =>
    have hin := (coresAfter_input_and_absorption c n H.hu H.hIn H.hH H.hLabel j).2
    have hbm : b ∈ mergeOutput 6 (c.p.capW1 n) _ := hb.1
    obtain ⟨B, hB, hβB, hsub⟩ := mergeOutput_ancestral_ball hD hin hbm hβ
    rcases hB with ⟨b', hb', rfl⟩ | ⟨β', hβ', hgen, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := ih hb' hβB
      exact ⟨h1, by omega, h3.trans hsub⟩
    · have he : β = β' := Sum.inr.inj (mem_singleton_iff.mp
        (show Sum.inr β ∈ ({Sum.inr β'} : Set (Record d ⊕ Label d)) from hβB))
      subst he
      exact ⟨hβ', by omega, hsub⟩

/-- The balls of every round are isolated at separation `6`. -/
theorem recordsSeal_coresAfter_isolated (H : MergeData c n z u T N) (j : ℕ) :
    IsIsolated 6 (c.coresAfter (c.activeAfter n) n j) := by
  cases j with
  | zero =>
    exact mergeOutput_isolated_of_pos_weight (D := 6) (W := c.p.capW0 n)
      fun B hB => (H.hIn.1 B hB).2.2.1
  | succ j =>
    have hin := (coresAfter_input_and_absorption c n H.hu H.hIn H.hH H.hLabel j).2
    exact (mergeOutput_isolated_of_pos_weight (D := 6) (W := c.p.capW1 n)
      fun B hB => (hin.1 B hB).2.2.1).mono fun _ hb => hb.1

/-- **A ball with no label of round `j` is unchanged by round `j`** (Section 13). -/
theorem recordsSeal_core_unchanged (H : MergeData c n z u T N) (j : ℕ) {b' b'' : CoreBall d}
    (hb' : b' ∈ c.coresAfter (c.activeAfter n) n (j + 1))
    (hb'' : b'' ∈ c.coresAfter (c.activeAfter n) n j) {q : Record d}
    (hq' : Sum.inl q ∈ b'.ancestry) (hq'' : Sum.inl q ∈ b''.ancestry)
    (hno : ∀ β, Sum.inr β ∈ b'.ancestry → β.generation < max 9 (n - 3) + j) :
    b' = ({ b'' with weight := 1 } : CoreBall d) := by
  obtain ⟨hcores, hFj⟩ := coresAfter_input_and_absorption c n H.hu H.hIn H.hH H.hLabel j
  let τ : Record d ⊕ Label d → Prop := fun a =>
    ∃ β ∈ (c.st n).labels, β.generation = max 9 (n - 3) + j ∧ a = Sum.inr β
  have hiso : IsIsolated 6 ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) ''
      c.coresAfter (c.activeAfter n) n j) := by
    rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ hne
    have h := recordsSeal_coresAfter_isolated H j hb₁ hb₂ (fun h => hne (by rw [h]))
    exact h
  have hFl : ∀ B ∈ {b | ∃ β ∈ (c.st n).labels, β.generation = max 9 (n - 3) + j ∧
      b = RepairCtx.labelBall β}, ∃ a ∈ B.ancestry, τ a := by
    rintro _ ⟨β, hβ, hgen, rfl⟩
    exact ⟨Sum.inr β, mem_singleton _, β, hβ, hgen, rfl⟩
  have hb'F : b' ∈ mergeOutput 6 (c.p.capW1 n) _ := hb'.1
  have hFc := recordsSeal_round_unmerged (D := 6) (W := c.p.capW1 n) τ hiso hFl _ b' hb'F
    (fun a ha hτ => by
      obtain ⟨β, -, hgen, rfl⟩ := hτ
      have := hno β ha
      omega)
  obtain ⟨b₃, hb₃, rfl⟩ := hFc
  by_contra hne
  have hb₃eq : b₃ = b'' := by
    by_contra hne'
    exact Set.disjoint_left.mp (hcores.2.1 hb₃ hb'' hne') hq' hq''
  exact hne (by rw [hb₃eq])

/-- The ball of a record after round `j` lies in its ball after any later round. -/
theorem recordsSeal_core_ancestor (H : MergeData c n z u T N) {q : Record d} :
    ∀ i, ∀ b ∈ c.coresAfter (c.activeAfter n) n i, Sum.inl q ∈ b.ancestry →
      ∀ j ≤ i, ∃ b₁ ∈ c.coresAfter (c.activeAfter n) n j, Sum.inl q ∈ b₁.ancestry ∧
        b₁.carrier ⊆ b.carrier := by
  intro i
  induction i with
  | zero =>
    intro b hb hq j hj
    obtain rfl : j = 0 := by omega
    exact ⟨b, hb, hq, Subset.rfl⟩
  | succ i ih =>
    intro b hb hq j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hlt | rfl
    · have hin := (coresAfter_input_and_absorption c n H.hu H.hIn H.hH H.hLabel i).2
      have hbm : b ∈ mergeOutput 6 (c.p.capW1 n) _ := hb.1
      obtain ⟨B, hB, hqB, hsub⟩ := mergeOutput_ancestral_ball (by norm_num : (1 : ℝ) ≤ 6) hin hbm hq
      rcases hB with ⟨b', hb', rfl⟩ | ⟨β, -, -, rfl⟩
      · obtain ⟨b₁, hb₁, hq₁, hs₁⟩ := ih b' hb' hqB j (by omega)
        exact ⟨b₁, hb₁, hq₁, hs₁.trans hsub⟩
      · have : Sum.inl q = (Sum.inr β : Record d ⊕ Label d) :=
          mem_singleton_iff.mp (show Sum.inl q ∈ ({Sum.inr β} : Set (Record d ⊕ Label d)) from hqB)
        cases this
    · exact ⟨b, hb, hq, Subset.rfl⟩

/-- **Growth of a core** (Section 13): a ball of a later round containing the record `q` contains the
ball of round `j + 1` containing `q`; if it has no label of a generation above `max(9, n-3) + j`
in its ancestry the two have the same carrier. -/
theorem recordsSeal_core_growth (H : MergeData c n z u T N) (j : ℕ) {q : Record d}
    {b₁ : CoreBall d} (hb₁ : b₁ ∈ c.coresAfter (c.activeAfter n) n (j + 1))
    (hq₁ : Sum.inl q ∈ b₁.ancestry) :
    ∀ i, j + 1 ≤ i → ∀ b ∈ c.coresAfter (c.activeAfter n) n i, Sum.inl q ∈ b.ancestry →
      b₁.carrier ⊆ b.carrier ∧
        ((∀ β, Sum.inr β ∈ b.ancestry → β.generation ≤ max 9 (n - 3) + j) →
          b.carrier = b₁.carrier) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro b hb hq
    have : b = b₁ := by
      by_contra hne
      have hd := ((coresAfter_input_and_absorption c n H.hu H.hIn H.hH H.hLabel (j + 1)).1.2.1)
        hb hb₁ hne
      exact Set.disjoint_left.mp hd hq hq₁
    subst this
    exact ⟨Subset.rfl, fun _ => rfl⟩
  | succ i hi ih =>
    intro b hb hq
    have hin := (coresAfter_input_and_absorption c n H.hu H.hIn H.hH H.hLabel i).2
    have hbm : b ∈ mergeOutput 6 (c.p.capW1 n) _ := hb.1
    obtain ⟨B, hB, hqB, hsub⟩ := mergeOutput_ancestral_ball (by norm_num : (1 : ℝ) ≤ 6) hin hbm hq
    rcases hB with ⟨b', hb', rfl⟩ | ⟨β, -, -, rfl⟩
    · obtain ⟨h1, h2⟩ := ih b' hb' hqB
      refine ⟨h1.trans hsub, fun hno => ?_⟩
      have hunch := recordsSeal_core_unchanged H i hb hb' hq hqB (fun β hβ => by
        have := hno β hβ
        omega)
      have hanc : b'.ancestry = b.ancestry := by rw [hunch]
      have := h2 (fun β hβ => hno β (hanc ▸ hβ))
      rw [hunch]
      exact this
    · have : Sum.inl q = (Sum.inr β : Record d ⊕ Label d) :=
        mem_singleton_iff.mp (show Sum.inl q ∈ ({Sum.inr β} : Set (Record d ⊕ Label d)) from hqB)
      cases this

end Cores

end IsotropicDrift.Construction.RecordsSeal

end
