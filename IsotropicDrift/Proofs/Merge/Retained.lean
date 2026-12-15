/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Merge.Round
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# Bounds and regularity of a retained family

Weight growth pays for the increase in radius, and each retained ball contains its component.
-/

public section

namespace IsotropicDrift.Construction

open Set
open scoped ENat

variable {d : ℕ} {ι : Type*} {D u s : ℝ} {W : ℕ} {F : Set (MBall d ι)}
variable {A B M : MBall d ι}

theorem component_mem_of_joined (hA : A ∈ joinComponent D F B) (hC : M ∈ F)
    (hj : IsJoined D A M) : M ∈ joinComponent D F B :=
  Relation.ReflTransGen.tail hA ⟨hC, hj⟩

theorem weight_add_ncard_sub_one_le_sum {S : Set (MBall d ι)} (hfin : S.Finite)
    (hp : ∀ A ∈ S, 1 ≤ A.weight) (hA : A ∈ S) :
    A.weight + (S.ncard - 1) ≤ ∑ B ∈ hfin.toFinset, B.weight := by
  classical
  have hm := hfin.mem_toFinset.mpr hA
  have hw : (hfin.toFinset.erase A).card ≤ ∑ B ∈ hfin.toFinset.erase A, B.weight := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_le_sum fun B (hB : B ∈ hfin.toFinset.erase A) =>
        hp B (hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hB)))
  rw [← Finset.sum_erase_add _ _ hm, ncard_eq_toFinset_card S hfin, ← Finset.card_erase_of_mem hm]
  simpa only [Nat.add_comm A.weight] using Nat.add_le_add_right hw A.weight

private theorem linear_le_merge_pow (hD : 1 ≤ D) (n : ℕ) :
    1 + 2 * D * n ≤ (4 * D + 4) ^ n := by
  have hK : 1 ≤ 4 * D + 4 := by linarith only [hD]
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 1 ≤ (4 * D + 4) ^ n := one_le_pow₀ hK
    have hc : 0 ≤ 4 * D + 4 - 1 := sub_nonneg.mpr hK
    have hstep := mul_le_mul_of_nonneg_right hp hc
    rw [Nat.cast_succ, pow_succ]
    linarith only [ih, hD, hstep]

private theorem component_carrier_subset_closedEBall_of_component {r : ℝ} {n : ℕ}
    (hD : 0 ≤ D) (hr₀ : 0 ≤ r) (hr : ∀ A ∈ joinComponent D F B, A.radius ≤ r)
    (hB : B ∈ F) (hreach : joinReach D F B n = joinComponent D F B) :
    (⋃ A ∈ joinComponent D F B, A.carrier) ⊆ closedEBall B.center ((1 + 2 * D * n) * r) := by
  let S := joinComponent D F B
  have hc : joinComponent D S B = S := by
    apply (joinComponent_subset (F := S) (D := D) mem_joinComponent_self).antisymm
    intro A hA
    change Relation.ReflTransGen (fun a b => b ∈ F ∧ IsJoined D a b) B A at hA
    induction hA with
    | refl => exact mem_joinComponent_self
    | tail h e ih => exact Relation.ReflTransGen.tail ih ⟨Relation.ReflTransGen.tail h e, e.2⟩
  have he : ∀ j, joinReach D S B j = joinReach D F B j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      ext A
      change (A ∈ joinReach D S B j ∨ (A ∈ S ∧ ∃ C ∈ joinReach D S B j, IsJoined D C A)) ↔
        (A ∈ joinReach D F B j ∨ (A ∈ F ∧ ∃ C ∈ joinReach D F B j, IsJoined D C A))
      rw [ih]
      apply or_congr_right
      constructor
      · exact fun ⟨hA, h⟩ => ⟨joinComponent_subset hB hA, h⟩
      · rintro ⟨hA, C, hC, hj⟩
        exact ⟨component_mem_of_joined (joinReach_subset_component j hC) hA hj, C, hC, hj⟩
  change (⋃ A ∈ S, A.carrier) ⊆ _
  rw [← hc]
  exact component_carrier_subset_closedEBall hD hr₀ hr mem_joinComponent_self
    ((he n).trans (hreach.trans hc.symm))

private theorem merged_radius_le (hD : 1 ≤ D) (hF : IsMergeInput s F)
    (hr : ∀ B ∈ F, B.radius ≤ (4 * D + 4) ^ (B.weight - 1) * u)
    (hB : B ∈ F) (hfin : (joinComponent D F B).Finite)
    (hm : IsMergedBall (joinComponent D F B) M) :
    M.radius ≤ (4 * D + 4) ^ (M.weight - 1) * u := by
  let S := joinComponent D F B
  let k := S.ncard
  let K := 4 * D + 4
  have hk : 0 < k := ncard_pos hfin |>.mpr ⟨B, mem_joinComponent_self⟩
  have hK : 1 ≤ K := by dsimp [K]; linarith only [hD]
  have hu : 0 ≤ u := by
    have h := (hF.1 B hB).1.trans (hr B hB)
    exact nonneg_of_mul_nonneg_right h (pow_pos (lt_of_lt_of_le zero_lt_one hK) _)
  have hw := hm.2.1.unique (finite_weight_isLUB hfin)
  have hweight (A : MBall d ι) (hA : A ∈ S) : A.weight + (k - 1) ≤ M.weight := by
    rw [hw]
    exact weight_add_ncard_sub_one_le_sum hfin
      (fun C hC => (hF.1 C (joinComponent_subset hB hC)).2.2.1) hA
  have hkW : k ≤ M.weight := by
    have h := hweight B mem_joinComponent_self
    have hp := (hF.1 B hB).2.2.1
    omega
  have hb : ∀ A ∈ S, A.radius ≤ K ^ (M.weight - k) * u := by
    intro A hAS
    exact (hr A (joinComponent_subset hB hAS)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hK (by have := hweight A hAS; omega)) hu)
  have hreach : joinReach D F B (k - 1) = S := by
    apply joinReach_eq_component_of_encard_le
    rw [← hfin.cast_ncard_eq, show k - 1 + 1 = k by omega]
  have hU : M.radius ≤ (1 + 2 * D * (k - 1 : ℕ)) * (K ^ (M.weight - k) * u) :=
    hm.1.2 B.center _ (component_carrier_subset_closedEBall_of_component (by linarith only [hD])
      (mul_nonneg (pow_nonneg (zero_le_one.trans hK) _) hu) hb hB hreach)
  calc
    _ ≤ (1 + 2 * D * (k - 1 : ℕ)) * (K ^ (M.weight - k) * u) := hU
    _ ≤ K ^ (k - 1) * (K ^ (M.weight - k) * u) :=
      mul_le_mul_of_nonneg_right (linear_le_merge_pow hD (k - 1))
        (mul_nonneg (pow_nonneg (zero_le_one.trans hK) _) hu)
    _ = _ := by
      rw [← mul_assoc, ← pow_add, show k - 1 + (M.weight - k) = M.weight - 1 by omega]

theorem mergeRound_retained_bounds (hD : 1 ≤ D) (hF : IsMergeInput s F)
    (hr : ∀ B ∈ F, B.radius ≤ (4 * D + 4) ^ (B.weight - 1) * u)
    (hM : M ∈ mergeRoundSet D W F) :
    0 ≤ M.radius ∧ 1 ≤ M.weight ∧ M.weight ≤ W ∧
      M.radius ≤ (4 * D + 4) ^ (M.weight - 1) * u ∧ M.ancestry.Nonempty := by
  obtain ⟨B, hB, hc, hs⟩ := hM
  have hfin := component_finite hF hB hc
  obtain ⟨hsub, hw, ha⟩ := mergeRound_seed_data hfin hs
  have hBS : B ∈ joinComponent D F B := mem_joinComponent_self
  obtain ⟨hb₀, _, hb₁, a, haB⟩ := hF.1 B hB
  have hw' := weight_add_ncard_sub_one_le_sum hfin
    (fun A hA => (hF.1 A (joinComponent_subset hB hA)).2.2.1) hBS
  have hk := weightSum_le_cap hfin hc
  rw [← hw] at hw' hk
  have hnonneg : 0 ≤ M.radius :=
    (PDE.vecEuclideanNorm_nonneg _).trans
      (show PDE.vecEuclideanNorm (B.center - M.center) ≤ M.radius from
        hsub B hBS (B.center_mem_carrier hb₀))
  refine ⟨hnonneg, by omega, hk, ?_, ⟨a, ha.symm ▸ mem_iUnion₂.mpr ⟨B, hBS, haB⟩⟩⟩
  rcases hs with ⟨_, rfl⟩ | ⟨_, hm⟩
  · exact hr M hB
  · exact merged_radius_le hD hF hr hB hfin hm

theorem mergeRound_ancestry_disjoint (hD : 0 ≤ D) (hF : IsMergeInput s F) :
    (mergeRoundSet D W F).PairwiseDisjoint MBall.ancestry := by
  intro M hM N hN hne
  obtain ⟨B, hB, hc, hMB⟩ := hM
  obtain ⟨C, hC, hd, hNC⟩ := hN
  have haM := (mergeRound_seed_data (component_finite hF hB hc) hMB).2.2
  have haN := (mergeRound_seed_data (component_finite hF hC hd) hNC).2.2
  apply disjoint_left.mpr
  intro a ha ha'
  obtain ⟨A, hA, haA⟩ := mem_iUnion₂.mp (haM ▸ ha)
  obtain ⟨A', hA', haA'⟩ := mem_iUnion₂.mp (haN ▸ ha')
  have he : A = A' := by
    by_contra hne'
    exact (disjoint_left.mp (hF.2.1 (joinComponent_subset hB hA)
      (joinComponent_subset hC hA') hne')) haA haA'
  subst A'
  have hAB := joinComponent_eq hB hA
  have hAC := joinComponent_eq hC hA'
  exact hne (mergeRound_seed_unique hD hF (joinComponent_subset hB hA) (hAB.symm ▸ hc)
    (mergeRound_seed_change hB hA hMB) (mergeRound_seed_change hC hA' hNC))

private theorem mergeRound_locallyFinite (hD : 0 ≤ D) (hF : IsMergeInput s F)
    {r : ℝ} (hr : ∀ M ∈ mergeRoundSet D W F, M.radius ≤ r)
    (E : Set (PDE.Vec d)) (hE : Bornology.IsBounded E) :
    {M ∈ mergeRoundSet D W F | (M.carrier ∩ E).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PDE.Vec d)).mp hE
  let K := Metric.closedBall (0 : PDE.Vec d) (2 * r + R)
  let T := {B ∈ F | (B.carrier ∩ K).Nonempty}
  have hT : T.Finite := hF.2.2 K Metric.isBounded_closedBall
  let out (B : MBall d ι) : Set (MBall d ι) :=
    {M | ¬ IsOverCap W (joinComponent D F B) ∧
      ((joinComponent D F B = {B} ∧ M = B) ∨
        ((joinComponent D F B).Nontrivial ∧ IsMergedBall (joinComponent D F B) M))}
  have hfin (B : MBall d ι) (hB : B ∈ T) : (out B).Finite := by
    exact Set.Subsingleton.finite fun _ hm _ hn => mergeRound_seed_unique hD hF hB.1 hm.1 hm.2 hn.2
  apply (hT.biUnion hfin).subset
  rintro M ⟨hM, x, hxM, hxE⟩
  have hMr := hr M hM
  obtain ⟨B, hB, hc, hb⟩ := hM
  have hBc := B.center_mem_carrier (hF.1 B hB).1
  have hBM := (mergeRound_seed_data (component_finite hF hB hc) hb).1 B mem_joinComponent_self hBc
  have hdist := norm_sub_triangle B.center M.center x
  rw [PDE.vecEuclideanNorm_sub_comm M.center x] at hdist
  have hBx : dist B.center x ≤ 2 * r := by
    rw [dist_eq_norm]
    exact (PDE.norm_le_vecEuclideanNorm _).trans (hdist.trans
      ((add_le_add ((show _ ≤ M.radius from hBM).trans hMr)
        ((show _ ≤ M.radius from hxM).trans hMr)).trans_eq (by ring)))
  exact mem_iUnion₂.mpr ⟨B, ⟨hB, B.center, hBc, Metric.mem_closedBall.mpr
    ((dist_triangle _ _ _).trans (add_le_add hBx (hR hxE)))⟩, hc, hb⟩

theorem mergeRound_isMergeInput (hD : 1 ≤ D) (hF : IsMergeInput s F)
    (hr : ∀ B ∈ F, B.radius ≤ (4 * D + 4) ^ (B.weight - 1) * u) :
    IsMergeInput ((4 * D + 4) ^ (W - 1) * u) (mergeRoundSet D W F) := by
  have hdata := fun (M : MBall d ι) => mergeRound_retained_bounds (W := W) hD hF hr (M := M)
  have hbound (M : MBall d ι) (hM : M ∈ mergeRoundSet D W F) :
      M.radius ≤ (4 * D + 4) ^ (W - 1) * u := by
    obtain ⟨h₀, _, hW, hrad, _⟩ := hdata M hM
    have hK : 1 ≤ 4 * D + 4 := by linarith only [hD]
    have hu := nonneg_of_mul_nonneg_right (h₀.trans hrad)
      (pow_pos (zero_lt_one.trans_le hK) (M.weight - 1))
    exact hrad.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hK (Nat.sub_le_sub_right hW 1)) hu)
  exact ⟨fun M hM => ⟨(hdata M hM).1, hbound M hM, (hdata M hM).2.1, (hdata M hM).2.2.2.2⟩,
    mergeRound_ancestry_disjoint (by linarith only [hD]) hF,
    mergeRound_locallyFinite (by linarith only [hD]) hF hbound⟩

end IsotropicDrift.Construction
