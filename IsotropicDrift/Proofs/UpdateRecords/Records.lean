/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# Active records and the least balls of their clusters (Section 13)
-/

public section

open Set PDE

namespace IsotropicDrift.Construction.UpdateRecords

open IsotropicDrift.Construction

variable {d : ℕ} {c : RepairCtx d} {q : Record d}

/-- A record active after output `n` is a record, of date at most `n` and at least `n - 8`. -/
theorem activeAfter_record {n : ℕ} (hq : q ∈ c.activeAfter n) :
    c.IsRecord q ∧ q.date ≤ n ∧ n < q.date + 9 := by
  induction n with
  | zero =>
    have h : q.date = 0 ∧ c.IsRecord q := hq
    exact ⟨h.2, h.1.le, by omega⟩
  | succ n ih =>
    rcases (show q ∈ c.recordsOfDate (n + 1) ∨
        q ∈ staysFrom (c.activeAfter n) n (c.admittedWith (c.activeAfter n) n) from hq) with h | h
    · exact ⟨h.2, h.1.le, by have := h.1; omega⟩
    · have h' := ih h.1
      have := h'.2.1
      exact ⟨h'.1, by omega, h.2.1⟩

/-- The records of date `n` are active after output `n`. -/
theorem mem_activeAfter_of_date {n : ℕ} (hq : q ∈ c.recordsOfDate n) : q ∈ c.activeAfter n := by
  cases n with
  | zero => exact hq
  | succ n => exact Or.inl hq

/-- A record that stays after output `n + 1` is active after output `n + 1`. -/
theorem stays_subset_activeAfter {n : ℕ} : c.stays n ⊆ c.activeAfter (n + 1) :=
  fun _ hq => Or.inr hq

theorem IsRecord.cluster_nonempty (hq : c.IsRecord q) (hb : 0 < c.bRad q.date) :
    (c.cluster q).Nonempty := by
  obtain ⟨x, hx⟩ := IsRawSites.nonempty hq.1
  exact ⟨x, eBall_subset_clusterSet hx (mem_eBall_self hb)⟩

theorem cluster_isBounded (c : RepairCtx d) (q : Record d) :
    Bornology.IsBounded (c.cluster q) := by
  have h : Bornology.IsBounded (⋃ x ∈ q.sites, eBall x (c.bRad q.date)) := by
    refine (Bornology.isBounded_biUnion_finset _).mpr fun x _ => ?_
    exact (closedEBall_isBounded x (c.bRad q.date)).subset fun y hy =>
      show vecEuclideanNorm (y - x) ≤ c.bRad q.date from
        (show vecEuclideanNorm (y - x) < c.bRad q.date from hy).le
  exact h

/-- Every record has a least ball. -/
theorem IsRecord.exists_leastBall (hq : c.IsRecord q) (hb : 0 < c.bRad q.date) :
    ∃ (y : Vec d) (r : ℝ), c.IsLeastBallOf q y r := by
  obtain ⟨m, hm, _⟩ := minEnclosingBall_existsUnique (c.cluster q)
    (IsRecord.cluster_nonempty hq hb) (cluster_isBounded c q)
  exact ⟨m.1, m.2, hm⟩

/-- The least ball of a record has radius at least `b_h`. -/
theorem IsRecord.bRad_le_radius (hd : 0 < d) (hq : c.IsRecord q) (hb : 0 < c.bRad q.date)
    {y : Vec d} {r : ℝ} (hy : c.IsLeastBallOf q y r) : c.bRad q.date ≤ r := by
  obtain ⟨x, hx⟩ := IsRawSites.nonempty hq.1
  let i : Fin d := ⟨0, hd⟩
  refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
  rcases le_or_gt t 0 with ht0 | ht0
  · obtain ⟨z, hz⟩ := IsRecord.cluster_nonempty hq hb
    exact ht0.trans ((vecEuclideanNorm_nonneg _).trans (hy.1 hz))
  let v : Vec d := t • basisVec i
  have hv : vecEuclideanNorm v = t := by
    rw [show v = t • basisVec i from rfl, vecEuclideanNorm_smul, vecEuclideanNorm_basisVec,
      abs_of_pos ht0, mul_one]
  have h₁ : x + v ∈ c.cluster q := eBall_subset_clusterSet hx (by
    change vecEuclideanNorm (x + v - x) < c.bRad q.date
    rwa [add_sub_cancel_left, hv])
  have h₂ : x - v ∈ c.cluster q := eBall_subset_clusterSet hx (by
    change vecEuclideanNorm (x - v - x) < c.bRad q.date
    rwa [sub_right_comm, sub_self, zero_sub, vecEuclideanNorm_neg, hv])
  have h₁' : vecEuclideanNorm (x + v - y) ≤ r := hy.1 h₁
  have h₂' : vecEuclideanNorm (x - v - y) ≤ r := hy.1 h₂
  have hxy : vecEuclideanNorm (x + v - (x - v)) = 2 * t := by
    have e : x + v - (x - v) = (2 : ℝ) • v := by module
    rw [e, vecEuclideanNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hv]
  have htri := norm_sub_triangle (x + v) y (x - v)
  rw [hxy, vecEuclideanNorm_sub_comm y] at htri
  linarith only [htri, h₁', h₂']

/-- The least ball of a record has radius at most `A_h`. -/
theorem IsRecord.radius_le_aRad (hq : c.IsRecord q) (hb : 0 < c.bRad q.date)
    {y : Vec d} {r : ℝ} (hy : c.IsLeastBallOf q y r) : r ≤ c.aRad q.date := by
  obtain ⟨x, hx⟩ := IsRecord.cluster_nonempty hq hb
  exact hy.2 x _ fun z hz => hq.2 z hz x hx

end IsotropicDrift.Construction.UpdateRecords
