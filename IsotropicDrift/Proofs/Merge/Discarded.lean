/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.Merge.Locality
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# Witnesses for discarded inputs

Expanding disjoint components back through the rounds preserves the total
weight of a finite witness and keeps each original carrier inside a witness ball.
-/

public section

namespace IsotropicDrift.Construction

open Set

variable {d : ℕ} {ι : Type*} {D u : ℝ} {W : ℕ} {F : Set (MBall d ι)}

private theorem mergeRound_expand_finset (hD : 0 ≤ D) (hF : IsMergeInput u F)
    (q : Finset (MBall d ι)) (hq : (q : Set (MBall d ι)) ⊆ mergeRoundSet D W F) :
    ∃ p : Finset (MBall d ι), (p : Set (MBall d ι)) ⊆ F ∧
      (∑ B ∈ p, B.weight) = ∑ M ∈ q, M.weight ∧
      ∀ B ∈ p, ∃ M ∈ q, B.carrier ⊆ M.carrier := by
  classical
  have out (M : {M // M ∈ q}) : ∃ B ∈ F, ¬ IsOverCap W (joinComponent D F B) ∧
      ((joinComponent D F B = {B} ∧ M.val = B) ∨
        ((joinComponent D F B).Nontrivial ∧ IsMergedBall (joinComponent D F B) M.val)) :=
    hq M.property
  choose seed hs hc ho using out
  let parents (M : {M // M ∈ q}) := (component_finite hF (hs M) (hc M)).toFinset
  have hmem (M : {M // M ∈ q}) (B : MBall d ι) :
      B ∈ parents M ↔ B ∈ joinComponent D F (seed M) := Finite.mem_toFinset _
  have hd : (q.attach : Set {M // M ∈ q}).PairwiseDisjoint parents := by
    intro M _ N _ hne
    apply Finset.disjoint_left.mpr
    intro B hBM hBN
    have hMB := (hmem M B).mp hBM
    have hNB := (hmem N B).mp hBN
    have hBF := joinComponent_subset (hs M) hMB
    have he := joinComponent_eq (hs M) hMB
    have hcap : ¬ IsOverCap W (joinComponent D F B) := he.symm ▸ hc M
    exact hne (Subtype.ext (mergeRound_seed_unique hD hF hBF hcap
      (mergeRound_seed_change (hs M) hMB (ho M))
      (mergeRound_seed_change (hs N) hNB (ho N))))
  refine ⟨q.attach.biUnion parents, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨M, _, hBM⟩ := Finset.mem_biUnion.mp hB
    exact joinComponent_subset (hs M) ((hmem M B).mp hBM)
  · rw [Finset.sum_biUnion hd]
    calc
      _ = ∑ M ∈ q.attach, M.val.weight := by
        apply Finset.sum_congr rfl
        intro M _
        exact (mergeRound_seed_data (component_finite hF (hs M) (hc M)) (ho M)).2.1.symm
      _ = _ := Finset.sum_attach q MBall.weight
  · intro B hB
    obtain ⟨M, _, hBM⟩ := Finset.mem_biUnion.mp hB
    exact ⟨M.val, M.property, (mergeRound_seed_data (component_finite hF (hs M) (hc M))
      (ho M)).1 B ((hmem M B).mp hBM)⟩

private theorem mergeRounds_expand_finset (hD : 1 ≤ D) (hF : IsMergeInput u F) (j : ℕ)
    (q : Finset (MBall d ι)) (hq : (q : Set (MBall d ι)) ⊆ mergeRoundsFn D W F j) :
    ∃ p : Finset (MBall d ι), (p : Set (MBall d ι)) ⊆ F ∧
      (∑ B ∈ p, B.weight) = ∑ M ∈ q, M.weight ∧
      ∀ B ∈ p, ∃ M ∈ q, B.carrier ⊆ M.carrier := by
  induction j generalizing q with
  | zero => exact ⟨q, hq, rfl, fun B hB => ⟨B, hB, Subset.rfl⟩⟩
  | succ j ih =>
    have hreg := (mergeRoundsFn_input (W := W) hD hF j).1
    obtain ⟨q', hq', hw', hsub'⟩ := mergeRound_expand_finset (zero_le_one.trans hD) hreg q hq
    obtain ⟨p, hp, hw, hsub⟩ := ih q' hq'
    refine ⟨p, hp, hw.trans hw', ?_⟩
    intro B hB
    obtain ⟨A, hA, hBA⟩ := hsub B hB
    obtain ⟨M, hM, hAM⟩ := hsub' A hA
    exact ⟨M, hM, hBA.trans hAM⟩

private theorem mergeRound_containing_ball (hD : 0 ≤ D) (hF : IsMergeInput u F) {B : MBall d ι}
    (hB : B ∈ F) (hc : ¬ IsOverCap W (joinComponent D F B)) :
    ∃ M ∈ mergeRoundSet D W F, B.carrier ⊆ M.carrier ∧ B.ancestry ⊆ M.ancestry := by
  rcases joinComponent_eq_singleton_or_nontrivial (D := D) (F := F) (B := B) with he | hn
  · exact ⟨B, ⟨B, hB, hc, Or.inl ⟨he, rfl⟩⟩, Subset.rfl, Subset.rfl⟩
  · obtain ⟨M, hm⟩ := (mergeRoundSet_isMergeRound hD hF (W := W)).1 B hB hc hn
    refine ⟨M, ⟨B, hB, hc, Or.inr ⟨hn, hm⟩⟩, ?_, ?_⟩
    · exact fun _ hx => hm.1.1 (mem_iUnion₂.mpr ⟨B, mem_joinComponent_self, hx⟩)
    · exact fun _ ha => hm.2.2.symm ▸ mem_iUnion₂.mpr ⟨B, mem_joinComponent_self, ha⟩

private theorem overCap_of_overCap_round (hD : 1 ≤ D) (hW : 1 ≤ W) (hF : IsMergeInput u F)
    (j : ℕ) {B M : MBall d ι} (hB : B ∈ F) (hM : M ∈ mergeRoundsFn D W F j)
    (hBM : B.carrier ⊆ M.carrier)
    (hc : IsOverCap W (joinComponent D (mergeRoundsFn D W F j) M)) :
    IsOverCap W {B' ∈ F | ∃ x ∈ B'.carrier, ∃ z ∈ B.carrier,
      PDE.vecEuclideanNorm (x - z) ≤ (W : ℝ) ^ 2 * (4 * D + 4) ^ W * u} := by
  let s := (4 * D + 4) ^ (W - 1) * u
  let L := (2 * D * W + 2) * s
  let P := mergeRoundsFn D W F j
  have hu : 0 ≤ u := (hF.1 B hB).1.trans (hF.1 B hB).2.1
  have hD₀ := zero_le_one.trans hD
  have hs : 0 ≤ s := mul_nonneg (pow_nonneg (by linarith only [hD]) _) hu
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hbudget : L ≤ (W : ℝ) ^ 2 * (4 * D + 4) ^ W * u :=
    (le_mul_of_one_le_left hL (by exact_mod_cast hW : (1 : ℝ) ≤ W)).trans (merge_search_budget hD hW hu)
  have hP : IsMergeInput s P := (mergeRoundsFn_input (W := W) hD hF j).1
  have hcap : IsOverCap W (joinReach D P M W) :=
    (joinReach_cap hM (fun A hA => (hP.1 A hA).2.2.1)).resolve_right (fun h => h.2 hc)
  obtain ⟨q, hq, hw⟩ := hcap
  obtain ⟨p, hp, hwp, hpq⟩ := mergeRounds_expand_finset hD hF j q
    (hq.trans ((joinReach_subset_component W).trans (joinComponent_subset hM)))
  refine ⟨p, ?_, hwp ▸ hw⟩
  intro B' hB'
  obtain ⟨C, hC, hBC⟩ := hpq B' hB'
  have hx := B'.center_mem_carrier (hF.1 B' (hp hB')).1
  have hz := B.center_mem_carrier (hF.1 B hB).1
  have hxC : PDE.vecEuclideanNorm (B'.center - C.center) ≤ C.radius := hBC hx
  have hzM : PDE.vecEuclideanNorm (M.center - B.center) ≤ M.radius := by
    rw [PDE.vecEuclideanNorm_sub_comm M.center B.center]
    exact hBM hz
  have hreach := joinReach_center_le hD₀ hs (fun A hA => (hP.1 A hA).2.1) hM (hq hC)
  have hCr := (hP.1 C (joinComponent_subset hM (joinReach_subset_component W (hq hC)))).2.1
  refine ⟨hp hB', B'.center, hx, B.center, hz, ?_⟩
  apply le_trans _ hbudget
  calc
    _ ≤ PDE.vecEuclideanNorm (B'.center - C.center) +
        PDE.vecEuclideanNorm (C.center - B.center) := norm_sub_triangle _ _ _
    _ ≤ s + (2 * D * s * W + s) := add_le_add (hxC.trans hCr)
      ((norm_sub_triangle C.center M.center B.center).trans
        (add_le_add hreach (hzM.trans (hP.1 M hM).2.1)))
    _ = L := by dsimp only [L]; ring

/-- **Merges (a), discarded inputs** (Section 13): an input ball lies in a retained ball containing its
ancestry, or the inputs within `W²(4D+4)^W u` of it have total weight greater than `W`. -/
theorem ballMerge_discarded (D : ℝ) (hD : 1 ≤ D) (W : ℕ) (u : ℝ) (F G : Set (MBall d ι))
    (hF : IsMergeInput u F) (h : IsBallMerge D W F G) :
    ∀ B ∈ F, (∃ M ∈ G, B.carrier ⊆ M.carrier ∧ B.ancestry ⊆ M.ancestry) ∨
      IsOverCap W {B' ∈ F | ∃ x ∈ B'.carrier, ∃ z ∈ B.carrier,
        PDE.vecEuclideanNorm (x - z) ≤ (W : ℝ) ^ 2 * (4 * D + 4) ^ W * u} := by
  intro B hB
  by_cases hW : W = 0
  · subst W
    classical
    apply Or.inr
    have hx := B.center_mem_carrier (hF.1 B hB).1
    refine ⟨{B}, ?_, ?_⟩
    · intro B' hB'
      have he : B' = B := Finset.mem_singleton.mp hB'
      subst B'
      refine ⟨hB, B.center, hx, B.center, hx, ?_⟩
      rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
      simp
    · rw [Finset.sum_singleton]
      exact Nat.succ_le_iff.mp (hF.1 B hB).2.2.1
  have hW₁ : 1 ≤ W := by omega
  rw [ballMerge_eq_mergeRoundsFn hD hF h]
  suffices h : ∀ j, (∃ M ∈ mergeRoundsFn D W F j, B.carrier ⊆ M.carrier ∧ B.ancestry ⊆ M.ancestry) ∨
      IsOverCap W {B' ∈ F | ∃ x ∈ B'.carrier, ∃ z ∈ B.carrier,
        PDE.vecEuclideanNorm (x - z) ≤ (W : ℝ) ^ 2 * (4 * D + 4) ^ W * u} from h (max 1 W)
  intro j
  induction j with
  | zero => exact Or.inl ⟨B, hB, Subset.rfl, Subset.rfl⟩
  | succ j ih =>
    rcases ih with ⟨M, hM, hsub, ha⟩ | hc
    · by_cases hc : IsOverCap W (joinComponent D (mergeRoundsFn D W F j) M)
      · exact Or.inr (overCap_of_overCap_round hD hW₁ hF j hB hM hsub hc)
      · obtain ⟨N, hN, hMN, hMN'⟩ := mergeRound_containing_ball (zero_le_one.trans hD)
          (mergeRoundsFn_input (W := W) hD hF j).1 hM hc
        exact Or.inl ⟨N, hN, hsub.trans hMN, ha.trans hMN'⟩
    · exact Or.inr hc

end IsotropicDrift.Construction
