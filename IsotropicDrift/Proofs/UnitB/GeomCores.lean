/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.RepairConseq.Ancestry
import IsotropicDrift.Proofs.RepairConseq.MergeAncestry
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# Cores have records and positive radii

Every core of the repair consists of a record: its ancestry contains a `Sum.inl q`, the raw
cluster of `q` contains an open ball and lies in the core, so the core has positive radius.
-/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem RepairCtx.core_has_record (c : RepairCtx d) {n : ℕ} {u : ℝ}
    (hIn : IsMergeInput u (c.coreInputs (c.activeAfter n) n))
    {co : CoreBall d} (hco : co ∈ c.cores (c.activeAfter n) n) :
    ∃ q : Record d, Sum.inl q ∈ co.ancestry := by
  have h (j : ℕ) (B : CoreBall d) (hB : B ∈ c.coresAfter (c.activeAfter n) n j) :
      ∃ q : Record d, Sum.inl q ∈ B.ancestry := by
    cases j with
    | succ j => exact hB.2
    | zero =>
      obtain ⟨a, ha⟩ := ((mergeRoundsFn_input (W := c.p.capW0 n) (by norm_num : (1 : ℝ) ≤ 6)
        hIn _).1.1 B hB).2.2.2
      obtain ⟨M, hM, htag, _⟩ := mergeOutput_ancestral_ball (by norm_num : (1 : ℝ) ≤ 6) hIn hB ha
      obtain ⟨q', _, _, _, y, r, _, rfl⟩ := hM
      have : a = Sum.inl q' := mem_singleton_iff.mp htag
      exact ⟨q', this ▸ ha⟩
  exact h _ co hco

theorem RepairCtx.cluster_contains_ball (c : RepairCtx d) (hd : 0 < d) {q : Record d}
    (hq : q ∈ c.recordsOfDate q.date) :
    ∃ (x : Vec d) (b : ℝ), 0 < b ∧ eBall x b ⊆ c.cluster q := by
  obtain ⟨x₀, _, hS⟩ := hq.2.1
  refine ⟨x₀, c.bRad q.date, ?_, ?_⟩
  · unfold RepairCtx.bRad
    have := hierarchy_radius_pos c.p.S q.date
    have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    positivity
  · intro y hy
    refine mem_iUnion₂.mpr ⟨x₀, ?_, hy⟩
    have h0 : x₀ ∈ (q.sites : Set (Vec d)) := by
      rw [hS]
      exact Relation.ReflTransGen.refl
    exact h0

theorem RepairCtx.core_radius_pos (c : RepairCtx d) (hd : 0 < d) {n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hIn : IsMergeInput u (c.coreInputs (c.activeAfter n) n))
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hLabel : 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n ≤ u)
    {co : CoreBall d} (hco : co ∈ c.cores (c.activeAfter n) n) : 0 < co.radius := by
  obtain ⟨q, hq⟩ := c.core_has_record hIn hco
  obtain ⟨hrec, _, _, hsub⟩ := c.core_record hu hIn hH hLabel hco hq
  obtain ⟨x, b, hb, hball⟩ := c.cluster_contains_ball hd hrec
  let A : MBall d (Fin 0) := ⟨x, b / 2, 0, ∅⟩
  have hA : A.carrier ⊆ co.carrier := fun y hy =>
    hsub (hball (show vecEuclideanNorm (y - x) < b by
      have : vecEuclideanNorm (y - x) ≤ b / 2 := hy
      linarith only [this, hb]))
  have := MBall.radius_le_of_carrier_subset (ι := Fin 0) ⟨0, hd⟩ (A := A) (M := ⟨co.center, co.radius, 0, ∅⟩)
    (by change 0 ≤ b / 2; positivity) hA
  change b / 2 ≤ co.radius at this
  linarith only [this, hb]

end IsotropicDrift.Construction

end
