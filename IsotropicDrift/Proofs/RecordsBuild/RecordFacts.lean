/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.RepairConseq.MergeAncestry
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Records and their least balls (Section 13)

Every record active after an output is a record; its cluster is nonempty, and the least ball
`B̄_{r'}(y)` has `b_h ≤ r' ≤ A_h`, with a point of the cluster within `r'` of `y`.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {c : RepairCtx d}

theorem activeAfter_isRecord {q : Record d} {n : ℕ} (hq : q ∈ c.activeAfter n) :
    c.IsRecord q := by
  induction n with
  | zero => exact hq.2
  | succ n ih =>
    rcases (show q ∈ c.recordsOfDate (n + 1) ∪
        staysFrom (c.activeAfter n) n (c.admittedWith (c.activeAfter n) n) from hq) with h | h
    · exact h.2
    · exact ih h.1

theorem activeAfter_date_le {q : Record d} {n : ℕ} (hq : q ∈ c.activeAfter n) : q.date ≤ n := by
  induction n with
  | zero => exact (le_of_eq hq.1)
  | succ n ih =>
    rcases (show q ∈ c.recordsOfDate (n + 1) ∪
        staysFrom (c.activeAfter n) n (c.admittedWith (c.activeAfter n) n) from hq) with h | h
    · exact le_of_eq h.1
    · exact (ih h.1).trans (Nat.le_succ n)

theorem stays_subset_activeAfter {q : Record d} {n : ℕ} (hq : q ∈ c.stays n) :
    q ∈ c.activeAfter (n + 1) :=
  Or.inr hq

theorem RepairCtx.bRad_pos' (c : RepairCtx d) (hd : 0 < d) (h : ℕ) : 0 < c.bRad h := by
  have hs : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold RepairCtx.bRad ScaleParameters.r
  positivity

theorem RepairCtx.IsRecord.exists_site {q : Record d} (hq : c.IsRecord q) :
    ∃ x : PDE.Vec d, x ∈ (q.sites : Set (PDE.Vec d)) := by
  obtain ⟨x, _, hS⟩ := hq.1
  exact ⟨x, hS ▸ Relation.ReflTransGen.refl⟩

theorem RepairCtx.IsRecord.cluster_nonempty {q : Record d} (hq : c.IsRecord q)
    (hb : 0 < c.bRad q.date) : (c.cluster q).Nonempty := by
  obtain ⟨x, hx⟩ := hq.exists_site
  refine ⟨x, mem_iUnion₂.mpr ⟨x, hx, ?_⟩⟩
  change PDE.vecEuclideanNorm (x - x) < c.bRad q.date
  simpa only [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl] using hb

/-- The least ball of a record has a nonnegative radius, at most `A_h`, and contains the cluster. -/
theorem RepairCtx.IsRecord.least_ball_le {q : Record d} (hq : c.IsRecord q) (hb : 0 < c.bRad q.date)
    {y : PDE.Vec d} {r : ℝ} (hy : c.IsLeastBallOf q y r) :
    0 ≤ r ∧ r ≤ c.aRad q.date ∧ ∃ y₀ ∈ c.cluster q, PDE.vecEuclideanNorm (y₀ - y) ≤ r := by
  obtain ⟨x, hx⟩ := hq.cluster_nonempty hb
  exact ⟨(PDE.vecEuclideanNorm_nonneg _).trans (hy.1 hx),
    hy.2 x _ (fun z hz => hq.2 z hz x hx), x, hx, hy.1 hx⟩

/-- The least ball is at least as large as the balls `B_{b_h}(x)` of the cluster. -/
theorem RepairCtx.IsRecord.bRad_le_radius (hd : 0 < d) {q : Record d} (hq : c.IsRecord q)
    (hb : 0 < c.bRad q.date) {y : PDE.Vec d} {r : ℝ} (hy : c.IsLeastBallOf q y r) :
    c.bRad q.date ≤ r := by
  obtain ⟨x, hx⟩ := hq.exists_site
  obtain ⟨hr0, _⟩ := hq.least_ball_le hb hy
  by_contra! hrt
  set t := (r + c.bRad q.date) / 2 with ht
  have ht0 : 0 ≤ t := by rw [ht]; linarith only [hr0, hb]
  have htr : r < t := by rw [ht]; linarith only [hrt]
  have htb : t < c.bRad q.date := by rw [ht]; linarith only [hrt]
  have hsub : (⟨x, t, 1, (∅ : Set Unit)⟩ : MBall d Unit).carrier ⊆
      (⟨y, r, 1, (∅ : Set Unit)⟩ : MBall d Unit).carrier := by
    intro z hz
    have hz' : PDE.vecEuclideanNorm (z - x) ≤ t := hz
    exact hy.1 (mem_iUnion₂.mpr ⟨x, hx, lt_of_le_of_lt hz' htb⟩)
  exact absurd (MBall.radius_le_of_carrier_subset ⟨0, hd⟩ (A := ⟨x, t, 1, ∅⟩)
    (M := ⟨y, r, 1, ∅⟩) ht0 hsub) (not_le.mpr htr)

end IsotropicDrift.Construction

end
