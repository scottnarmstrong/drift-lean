/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.RepairConseq.MergeAncestry
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Repair.AbsorptionInputs
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.Merge.Round
import Mathlib.Data.Set.Card.Arithmetic

/-! # Ancestors of the retained repair balls -/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem RepairCtx.group_ancestor (c : RepairCtx d) {n : ℕ} {u : ℝ}
    (hin : IsMergeInput u (c.groupInputs (c.activeAfter n) n))
    {γ : GroupBall d} (hγ : γ ∈ c.groups (c.activeAfter n) n)
    {a : CandBall d} (ha : a ∈ γ.ancestry) :
    a ∈ c.candidates (c.activeAfter n) n ∧ Qualifies n a ∧
      closedEBall a.center (2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1)) ⊆ γ.carrier := by
  obtain ⟨B, ⟨_, a', ha', hq, _, rfl⟩, htag, hsub⟩ :=
    mergeOutput_ancestral_ball (by norm_num : (1 : ℝ) ≤ 4) hin hγ ha
  change a ∈ ({a'} : Set (CandBall d)) at htag
  obtain rfl := mem_singleton_iff.mp htag
  exact ⟨ha', hq, hsub⟩

theorem RepairCtx.candidate_ancestor (c : RepairCtx d) {n : ℕ} {u : ℝ}
    (hin : IsMergeInput u (c.candInputs (c.activeAfter n) n))
    {a : CandBall d} (ha : a ∈ c.candidates (c.activeAfter n) n)
    {co : CoreBall d} (hco : co ∈ a.ancestry) :
    co ∈ c.cores (c.activeAfter n) n ∧
      closedEBall co.center (c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * co.radius) ⊆ a.carrier := by
  have hD : 1 ≤ c.p.K.rSep := (by norm_num : (1 : ℝ) ≤ 6).trans (repair_sep_ge_six c.p.K)
  obtain ⟨B, ⟨co', hco', rfl⟩, htag, hsub⟩ := mergeOutput_ancestral_ball hD hin ha hco
  change co ∈ ({co'} : Set (CoreBall d)) at htag
  obtain rfl := mem_singleton_iff.mp htag
  refine ⟨hco', fun x hx => hsub ?_⟩
  change vecEuclideanNorm (x - co.center) ≤ _ at hx ⊢
  exact hx.trans (le_max_right _ _)

private theorem isRecord_of_active {c : RepairCtx d} {n : ℕ} {q : Record d}
    (hq : q ∈ c.activeAfter n) : c.IsRecord q := by
  induction n with
  | zero => exact hq.2
  | succ n ih =>
    rcases (show q ∈ c.recordsOfDate (n + 1) ∪
        staysFrom (c.activeAfter n) n (c.admittedWith (c.activeAfter n) n) from hq) with h | h
    · exact h.2
    · exact ih h.1

theorem RepairCtx.core_record (c : RepairCtx d) {n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hIn : IsMergeInput u (c.coreInputs (c.activeAfter n) n))
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hLabel : 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n ≤ u)
    {co : CoreBall d} (hco : co ∈ c.cores (c.activeAfter n) n)
    {q : Record d} (hq : Sum.inl q ∈ co.ancestry) :
    q ∈ c.recordsOfDate q.date ∧ n + 1 ≤ q.date + 9 ∧ q.date + 5 ≤ n + 1 ∧
      c.cluster q ⊆ co.carrier := by
  have h (j : ℕ) (B : CoreBall d)
      (hB : B ∈ c.coresAfter (c.activeAfter n) n j) (hq : Sum.inl q ∈ B.ancestry) :
      q ∈ c.recordsOfDate q.date ∧ n + 1 ≤ q.date + 9 ∧ q.date + 5 ≤ n + 1 ∧
        c.cluster q ⊆ B.carrier := by
    have hD : (1 : ℝ) ≤ 6 := by norm_num
    induction j generalizing B with
    | zero =>
      obtain ⟨M, hM, htag, hMB⟩ := mergeOutput_ancestral_ball hD hIn hB hq
      have hM₀ := (hIn.1 M hM).1
      obtain ⟨q', hq', hd₁, hd₂, y, r, hr, rfl⟩ := hM
      have hqq : q = q' := Sum.inl.inj (mem_singleton_iff.mp htag)
      subst q'
      exact ⟨⟨rfl, isRecord_of_active hq'⟩, hd₁, hd₂, fun x hx =>
        hMB ((hr.1 hx).trans (show r ≤ 2.3 * r by
          change 0 ≤ 2.3 * r at hM₀
          linarith only [hM₀]))⟩
    | succ j ih =>
      have hin := (coresAfter_input_and_absorption c n hu hIn hH hLabel j).2
      obtain ⟨M, hM, htag, hMB⟩ := mergeOutput_ancestral_ball hD hin hB.1 hq
      rcases hM with ⟨M, hM, rfl⟩ | ⟨β, _, _, rfl⟩
      · obtain ⟨hr, hd₁, hd₂, hsub⟩ := ih M hM htag
        exact ⟨hr, hd₁, hd₂, hsub.trans hMB⟩
      · cases mem_singleton_iff.mp htag
  exact h _ co hco hq

private theorem encard_finset_biUnion_le {ι κ : Type*} (s : Finset ι) (V : ι → Set κ)
    (w : ι → ℕ) (hw : ∀ i ∈ s, (V i).encard ≤ w i) :
    (⋃ i ∈ s, V i).encard ≤ ((∑ i ∈ s, w i : ℕ) : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have he : (⋃ j ∈ insert i s, V j) = V i ∪ ⋃ j ∈ s, V j := by
      ext x
      simp only [mem_iUnion, Finset.mem_insert, mem_union]
      constructor
      · rintro ⟨j, rfl | hj, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨j, hj, hx⟩
      · rintro (hx | ⟨j, hj, hx⟩)
        · exact ⟨i, Or.inl rfl, hx⟩
        · exact ⟨j, Or.inr hj, hx⟩
    rw [he, Finset.sum_insert hi, Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add (hw _ (Finset.mem_insert_self _ _))
      (ih fun j hj => hw j (Finset.mem_insert_of_mem hj)))

theorem mergeOutput_encard_ancestral_union_le {ι κ : Type*} {D u : ℝ} {W : ℕ}
    {F : Set (MBall d ι)} (hD : 1 ≤ D) (hF : IsMergeInput u F)
    (V : ι → Set κ) (hV : ∀ B ∈ F, (⋃ a ∈ B.ancestry, V a).encard ≤ B.weight)
    {M : MBall d ι} (hM : M ∈ mergeOutput D W F) :
    (⋃ a ∈ M.ancestry, V a).encard ≤ (W : ℕ∞) := by
  have aux (j : ℕ) (B : MBall d ι) (hB : B ∈ mergeRoundsFn D W F j) :
      (⋃ a ∈ B.ancestry, V a).encard ≤ B.weight := by
    induction j generalizing B with
    | zero => exact hV B hB
    | succ j ih =>
      obtain ⟨C, hC, hc, hparent⟩ := hB
      have hfin := component_finite (mergeRoundsFn_input (W := W) hD hF j).1 hC hc
      obtain ⟨_, hw, ha⟩ := mergeRound_seed_data hfin hparent
      rw [hw, ha]
      have he : (⋃ a ∈ ⋃ A ∈ joinComponent D (mergeRoundsFn D W F j) C, A.ancestry, V a) =
          ⋃ A ∈ hfin.toFinset, ⋃ a ∈ A.ancestry, V a := by
        ext x
        simp only [mem_iUnion, Finite.mem_toFinset]
        constructor
        · rintro ⟨a, ⟨A, hA, ha⟩, hx⟩
          exact ⟨A, hA, a, ha, hx⟩
        · rintro ⟨A, hA, a, ha, hx⟩
          exact ⟨a, ⟨A, hA, ha⟩, hx⟩
      rw [he]
      exact encard_finset_biUnion_le hfin.toFinset _ MBall.weight fun A hA =>
        ih A (joinComponent_subset hC ((Finite.mem_toFinset _).mp hA))
  have hw := (ballMerge_retained _ hD _ _ _ _ hF (mergeOutput_isBallMerge _ hD _ _ _ hF)).1 M hM
  exact (aux _ M hM).trans (by exact_mod_cast hw.2.1)

end IsotropicDrift.Construction
