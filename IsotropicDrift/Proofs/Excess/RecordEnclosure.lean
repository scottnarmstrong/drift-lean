/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.Merge.Enclosing

/-! # Enclosing the regions of a record at the next output (Section 12) -/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem active_record (c : RepairCtx d) {n : ℕ} {q : Record d} (hq : q ∈ c.activeAfter n) :
    c.IsRecord q ∧ q.date ≤ n := by
  induction n with
  | zero =>
    have h : q ∈ c.recordsOfDate 0 := hq
    exact ⟨h.2, (show q.date = 0 from h.1).le⟩
  | succ n ih =>
    rw [RepairCtx.activeAfter] at hq
    rcases hq with hq | hq
    · exact ⟨hq.2, hq.1.le⟩
    · exact ⟨(ih hq.1).1, (ih hq.1).2.trans (Nat.le_succ n)⟩

private theorem enclosure_radius_bounds {c : RepairCtx d} {q : Record d} (h : c.IsRecord q)
    (hb : 0 < c.bRad q.date) {y : Vec d} {r : ℝ} (hball : c.IsLeastBallOf q y r) :
    0 ≤ r ∧ r ≤ c.aRad q.date := by
  obtain ⟨x, _, hs⟩ := h.1
  have hx : x ∈ (q.sites : Set (Vec d)) := hs.symm ▸ Relation.ReflTransGen.refl
  have hb' : x ∈ eBall x (c.bRad q.date) := by
    change vecEuclideanNorm (x - x) < c.bRad q.date
    rwa [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  have hx' : x ∈ c.cluster q := mem_iUnion₂.mpr ⟨x, hx, hb'⟩
  exact ⟨(vecEuclideanNorm_nonneg _).trans (hball.1 hx'),
    hball.2 x _ (fun z hz => h.2 z hz x hx')⟩

private theorem exists_near_base_of_mem_region {D : Set (Hole d)} {B : Set (Vec d)}
    {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ h ∈ D, h.rootRadius ≤ C ∧ h.carrier ⊆ eBall h.rootCenter (1.01 * h.rootRadius))
    {x : Vec d} (hx : x ∈ region D B) : ∃ v ∈ B, vecEuclideanNorm (x - v) ≤ 2.86 * C := by
  rcases hx with hx | hx
  · exact ⟨x, hx, by rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; positivity⟩
  obtain ⟨D', hD', hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨⟨v, hv, hvB⟩, hx⟩ := mem_iUnion.mp hx
  have hu : vecEuclideanNorm (x - D'.rootCenter) < 1.01 * D'.rootRadius := (hD D' hD').2 hx
  have ht : vecEuclideanNorm (v - D'.rootCenter) < 1.85 * D'.rootRadius := hv
  have hnorm := norm_sub_triangle x D'.rootCenter v
  rw [vecEuclideanNorm_sub_comm D'.rootCenter v] at hnorm
  exact ⟨v, hvB, by linarith only [hu, ht, hnorm, (hD D' hD').1]⟩

private theorem region_subset_eBall {D : Set (Hole d)} {y : Vec d} {r C : ℝ}
    (hC : 0 ≤ C)
    (hD : ∀ h ∈ D, h.rootRadius ≤ C ∧ h.carrier ⊆ eBall h.rootCenter (1.01 * h.rootRadius)) :
    region D (eBall y r) ⊆ eBall y (r + 2.86 * C) := by
  intro x hx
  obtain ⟨v, hv, hdist⟩ := exists_near_base_of_mem_region hC hD hx
  have hvr : vecEuclideanNorm (v - y) < r := hv
  have ht := norm_sub_triangle x v y
  change vecEuclideanNorm (x - y) < r + 2.86 * C
  linarith only [hdist, hvr, ht]

private theorem record_base_radius_le {q : Record d} {t : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (ht : t < q.date + 9) : (2.1 + 0.01 * ((t : ℝ) - q.date)) * r ≤ 2.2 * r := by
  have ht' : (t : ℝ) < (q.date : ℝ) + 9 := by exact_mod_cast ht
  exact mul_le_mul_of_nonneg_right (by linarith only [ht']) hr

/-- Step 1(b), with one enclosing ball for the raw cluster of the owner.
The candidate and hole radius inputs are the bounds in Section 12. -/
theorem pending_region_subset_owner_ball (c : RepairCtx d) (n : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (hbRad : ∀ h, 0 < c.bRad h)
    (hD : ∀ s ∈ ({n, n + 1} : Set ℕ), ∀ D ∈ c.holes s,
      D.rootRadius ≤ 3 * b ∧ D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hCand : 9 ≤ n + 1 → ∀ α ∈ c.candidates (c.activeAfter n) n, cRad d * α.radius ≤ b)
    {e : PendingEntry d} (he : e ∈ c.pendingNext n) :
    c.IsRecord e.owner ∧ e.owner.date ≤ n ∧ n + 1 < e.owner.date + 9 ∧
    ∃ (y : Vec d) (r : ℝ), c.IsLeastBallOf e.owner y r ∧
      0 ≤ r ∧ r ≤ c.aRad e.owner.date ∧
      region (c.holes (n + 1)) (eBall e.baseCenter e.baseRadius) ⊆ eBall y (2.2 * r + 40 * b) := by
  have h3b := mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hb
  have hNew := hD (n + 1) (by simp)
  have hOld := hD n (by simp)
  rcases he with he | he
  · obtain ⟨q, hq, y, r, hball, rfl⟩ := he
    obtain ⟨hrec, hdate⟩ := active_record c hq.1
    have hAge : n + 1 < q.date + 9 := hq.2.1
    obtain ⟨hr, hrA⟩ := enclosure_radius_bounds hrec (hbRad _) hball
    have hRadius := record_base_radius_le hr hAge
    refine ⟨hrec, hdate, hAge, y, r, hball, hr, hrA, ?_⟩
    intro x hx
    have hx' := region_subset_eBall h3b hNew hx
    change vecEuclideanNorm (x - y) < (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date)) * r +
      2.86 * (3 * b) at hx'
    change vecEuclideanNorm (x - y) < 2.2 * r + 40 * b
    linarith only [hx', hRadius, hb]
  · obtain ⟨h9, α, hα, _, q, ⟨hq, hage, B, hB, hmeet⟩, rfl⟩ := he
    obtain ⟨y, r, hball, rfl⟩ := hB
    obtain ⟨hrec, hdate⟩ := active_record c hq
    have hAge : n + 1 < q.date + 9 := by omega
    obtain ⟨hr, hrA⟩ := enclosure_radius_bounds hrec (hbRad _) hball
    have hRadius := record_base_radius_le hr hAge
    obtain ⟨v, hv, hvα⟩ := hmeet
    have hvo := region_subset_eBall h3b hOld hv
    have hva := region_subset_eBall h3b hOld hvα
    change vecEuclideanNorm (v - y) < (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date)) * r +
      2.86 * (3 * b) at hvo
    change vecEuclideanNorm (v - α.center) < 6 * (cRad d * α.radius) + 2.86 * (3 * b) at hva
    refine ⟨hrec, hdate, hAge, y, r, hball, hr, hrA, ?_⟩
    intro x hx
    have hxa := region_subset_eBall h3b hNew hx
    change vecEuclideanNorm (x - α.center) < 6 * (cRad d * α.radius) + 2.86 * (3 * b) at hxa
    have hξ := norm_sub_triangle x α.center v
    rw [vecEuclideanNorm_sub_comm α.center v] at hξ
    have hxy := norm_sub_triangle x v y
    change vecEuclideanNorm (x - y) < 2.2 * r + 40 * b
    linarith only [hxa, hvo, hva, hξ, hxy, hRadius, hCand h9 α hα, hb]

end IsotropicDrift.Construction

end
