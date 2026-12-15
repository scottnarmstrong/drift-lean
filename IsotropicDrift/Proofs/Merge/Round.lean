/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.MergeFun
public import IsotropicDrift.Proofs.Merge.Reach
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# One round of the ball merge

A retained component has a finite weight sum and a unique representative.
-/

public section

namespace IsotropicDrift.Construction

open Set
open scoped ENat

variable {d : ℕ} {ι : Type*} {D u : ℝ} {W : ℕ} {F : Set (MBall d ι)}
variable {A B M : MBall d ι}

theorem joinReach_center_le {s : ℝ} (hD : 0 ≤ D)
    (hs : 0 ≤ s) (hr : ∀ A ∈ F, A.radius ≤ s) (hB : B ∈ F) {n : ℕ} (hA : A ∈ joinReach D F B n) :
    PDE.vecEuclideanNorm (A.center - B.center) ≤ 2 * D * s * n := by
  induction n generalizing A with
  | zero =>
    have he : A = B := mem_singleton_iff.mp hA
    subst A
    rw [Nat.cast_zero, mul_zero, sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
  | succ n ih =>
    have hA' := joinComponent_subset hB (joinReach_subset_component (n + 1) hA)
    change A ∈ joinReach D F B n ∪ _ at hA
    rcases hA with hA | ⟨_, C, hC, hCA⟩
    · calc
        _ ≤ 2 * D * s * n := ih hA
        _ ≤ 2 * D * s * (n + 1 : ℕ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) (by positivity)
    · have hAC : PDE.vecEuclideanNorm (A.center - C.center) ≤ 2 * D * s :=
        calc
          _ ≤ D * (A.radius + C.radius) := isJoined_comm.mp hCA
          _ ≤ D * (s + s) := mul_le_mul_of_nonneg_left
            (add_le_add (hr A hA') (hr C (joinComponent_subset hB (joinReach_subset_component n hC)))) hD
          _ = _ := by ring
      calc
        _ ≤ PDE.vecEuclideanNorm (A.center - C.center) +
            PDE.vecEuclideanNorm (C.center - B.center) := norm_sub_triangle _ _ _
        _ ≤ 2 * D * s + 2 * D * s * n := add_le_add hAC (ih hC)
        _ = _ := by push_cast; ring

theorem component_finite (hF : IsMergeInput u F) (hB : B ∈ F)
    (hc : ¬ IsOverCap W (joinComponent D F B)) : (joinComponent D F B).Finite :=
  finite_of_encard_le_coe <| encard_le_of_not_overCap
    (fun A hA => (hF.1 A (joinComponent_subset hB hA)).2.2.1) hc

theorem weightSum_le_cap {S : Set (MBall d ι)} (hS : S.Finite) (hc : ¬ IsOverCap W S) :
    ∑ A ∈ hS.toFinset, A.weight ≤ W := by
  by_contra! h
  exact hc ⟨hS.toFinset, by rw [Finite.coe_toFinset], h⟩

theorem finite_weight_isLUB {S : Set (MBall d ι)} (hS : S.Finite) :
    IsLUB {m : ℕ | ∃ s : Finset (MBall d ι), (↑s : Set (MBall d ι)) ⊆ S ∧
      m = ∑ B ∈ s, B.weight} (∑ B ∈ hS.toFinset, B.weight) := by
  classical
  have htop : (∑ B ∈ hS.toFinset, B.weight) ∈
      {m : ℕ | ∃ s : Finset (MBall d ι), (↑s : Set (MBall d ι)) ⊆ S ∧
        m = ∑ B ∈ s, B.weight} :=
    ⟨hS.toFinset, by rw [Finite.coe_toFinset], rfl⟩
  refine ⟨?_, fun _ h => h htop⟩
  rintro _ ⟨s, hs, rfl⟩
  exact Finset.sum_le_sum_of_subset (fun A hA => hS.mem_toFinset.mpr (hs hA))

theorem component_carrier_subset_closedEBall {s : ℝ} {n : ℕ} (hD : 0 ≤ D)
    (hs : 0 ≤ s) (hr : ∀ A ∈ F, A.radius ≤ s) (hB : B ∈ F)
    (hreach : joinReach D F B n = joinComponent D F B) :
    (⋃ A ∈ joinComponent D F B, A.carrier) ⊆ closedEBall B.center ((1 + 2 * D * n) * s) := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.mp hx
  have hx' : PDE.vecEuclideanNorm (x - A.center) ≤ s := (show _ ≤ A.radius from hxA).trans
    (hr A (joinComponent_subset hB hA))
  have hAB := joinReach_center_le hD hs hr hB (hreach ▸ hA)
  change PDE.vecEuclideanNorm (x - B.center) ≤ _
  calc
    _ ≤ PDE.vecEuclideanNorm (x - A.center) + PDE.vecEuclideanNorm (A.center - B.center) :=
      norm_sub_triangle _ _ _
    _ ≤ s + 2 * D * s * n := add_le_add hx' hAB
    _ = _ := by ring

private theorem component_ball_existsUnique (hD : 0 ≤ D) (hF : IsMergeInput u F)
    (hB : B ∈ F) (hc : ¬ IsOverCap W (joinComponent D F B)) :
    ∃! M, IsMergedBall (joinComponent D F B) M := by
  let S := joinComponent D F B
  have hfin : S.Finite := component_finite hF hB hc
  have hcard : S.encard ≤ (↑(W + 1) : ℕ∞) := by
    refine (encard_le_of_not_overCap
      (fun A hA => (hF.1 A (joinComponent_subset hB hA)).2.2.1) hc).trans ?_
    exact_mod_cast Nat.le_succ W
  have hne : (⋃ A ∈ S, A.carrier).Nonempty :=
    ⟨B.center, mem_iUnion₂.mpr ⟨B, mem_joinComponent_self, B.center_mem_carrier (hF.1 B hB).1⟩⟩
  have hbd : Bornology.IsBounded (⋃ A ∈ S, A.carrier) :=
    (closedEBall_isBounded _ _).subset
      (component_carrier_subset_closedEBall hD ((hF.1 B hB).1.trans (hF.1 B hB).2.1)
        (fun A hA => (hF.1 A hA).2.1) hB (joinReach_eq_component_of_encard_le hcard))
  obtain ⟨q, hq, hqu⟩ := minEnclosingBall_existsUnique _ hne hbd
  let M : MBall d ι := ⟨q.1, q.2, ∑ A ∈ hfin.toFinset, A.weight, ⋃ A ∈ S, A.ancestry⟩
  refine ⟨M, ⟨by simpa only [Prod.mk.eta] using hq, finite_weight_isLUB hfin, rfl⟩, ?_⟩
  intro N hN
  have he := hqu (N.center, N.radius) hN.1
  cases N
  congr 1
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he
  · exact hN.2.1.unique (finite_weight_isLUB hfin)
  · exact hN.2.2

theorem mergeRoundSet_isMergeRound (hD : 0 ≤ D) (hF : IsMergeInput u F) :
    IsMergeRound D W F (mergeRoundSet D W F) :=
  ⟨fun _ hB hc _ => (component_ball_existsUnique hD hF hB hc).exists, rfl⟩

theorem mergeRound_seed_unique (hD : 0 ≤ D) (hF : IsMergeInput u F) (hB : B ∈ F)
    (hc : ¬ IsOverCap W (joinComponent D F B)) {M N : MBall d ι}
    (hM : (joinComponent D F B = {B} ∧ M = B) ∨
      ((joinComponent D F B).Nontrivial ∧ IsMergedBall (joinComponent D F B) M))
    (hN : (joinComponent D F B = {B} ∧ N = B) ∨
      ((joinComponent D F B).Nontrivial ∧ IsMergedBall (joinComponent D F B) N)) : M = N := by
  rcases hM with ⟨he, rfl⟩ | ⟨hn, hm⟩ <;> rcases hN with ⟨he', rfl⟩ | ⟨hn', hh⟩
  · rfl
  · exact (not_nontrivial_singleton (he ▸ hn')).elim
  · exact (not_nontrivial_singleton (he' ▸ hn)).elim
  · exact (component_ball_existsUnique hD hF hB hc).unique hm hh

theorem mergeRound_seed_change {C : MBall d ι} (hB : B ∈ F)
    (hC : C ∈ joinComponent D F B)
    (hM : (joinComponent D F B = {B} ∧ M = B) ∨
      ((joinComponent D F B).Nontrivial ∧ IsMergedBall (joinComponent D F B) M)) :
    (joinComponent D F C = {C} ∧ M = C) ∨
      ((joinComponent D F C).Nontrivial ∧ IsMergedBall (joinComponent D F C) M) := by
  rw [joinComponent_eq hB hC]
  rcases hM with ⟨he, hm⟩ | hM
  · have heq : C = B := mem_singleton_iff.mp (he ▸ hC)
    exact Or.inl ⟨heq.symm ▸ he, hm.trans heq.symm⟩
  · exact Or.inr hM

theorem mergeRound_seed_data {S : Set (MBall d ι)} (hfin : S.Finite)
    (hM : (S = {B} ∧ M = B) ∨ (S.Nontrivial ∧ IsMergedBall S M)) :
    (∀ A ∈ S, A.carrier ⊆ M.carrier) ∧
      M.weight = ∑ A ∈ hfin.toFinset, A.weight ∧ M.ancestry = ⋃ A ∈ S, A.ancestry := by
  classical
  rcases hM with ⟨rfl, rfl⟩ | ⟨_, hm⟩
  · simp
  · exact ⟨fun A hA x hx => hm.1.1 (mem_iUnion₂.mpr ⟨A, hA, hx⟩),
      hm.2.1.unique (finite_weight_isLUB hfin), hm.2.2⟩

end IsotropicDrift.Construction
