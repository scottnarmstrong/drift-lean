/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.RemovalSupport
public import IsotropicDrift.Foundations.Clearing.AnnularTriangular
import PDEFoundation.Geometry.EuclideanBall.Topology

/-! # Processed and unprocessed balls in the finite removal geometry -/

public section

open Set

namespace IsotropicDrift.Foundations.Clearing

open PDE

variable {d : ℕ} {ι : Type*}

/-- The processed labels of Section 8, over all generations
from `k-1` down through 9. -/
@[expose] def removalProcessed (p : ι → Vec d) (ρ : ι → ℝ) (j : ι → ℕ)
    (k : ℕ) (S₀ : Set (Vec d)) : Set ι :=
  {i | 9 ≤ j i ∧ j i < k ∧ i ∈ removalProcessedAt p ρ j k S₀ (k - (j i + 1))}

private theorem removalSupport_mono (p : ι → Vec d) (ρ : ι → ℝ) (j : ι → ℕ)
    (k : ℕ) (S₀ : Set (Vec d)) : Monotone (removalSupport p ρ j k S₀) :=
  monotone_nat_of_le_succ fun n => by rw [removalSupport]; exact subset_union_left

private theorem closedDouble_subset_support {p : ι → Vec d} {ρ : ι → ℝ} {j : ι → ℕ}
    {k : ℕ} {S₀ : Set (Vec d)} {n : ℕ} {i : ι}
    (hi : i ∈ removalProcessedAt p ρ j k S₀ n) :
    euclideanClosedBall (p i) (2 * ρ i) ⊆ removalSupport p ρ j k S₀ (n + 1) := by
  rw [removalSupport]
  intro x hx
  exact Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩)

/-- Every processed double is contained in the final propagated support,
and the final support contains the seed, as in Section 8. -/
theorem removal_processed_support (p : ι → Vec d) (ρ : ι → ℝ) (j : ι → ℕ)
    (k : ℕ) (S₀ : Set (Vec d)) :
    S₀ ⊆ removalSupport p ρ j k S₀ (k - 9) ∧
    ∀ i ∈ removalProcessed p ρ j k S₀,
      euclideanClosedBall (p i) (2 * ρ i) ⊆ removalSupport p ρ j k S₀ (k - 9) := by
  have hmono := removalSupport_mono p ρ j k S₀
  refine ⟨hmono (Nat.zero_le _), fun i hi => ?_⟩
  obtain ⟨h9, hk, hhit⟩ := hi
  exact (closedDouble_subset_support hhit).trans (hmono (by omega))

private theorem processed_of_meets {p : ι → Vec d} {ρ : ι → ℝ} {j : ι → ℕ}
    {k : ℕ} {S₀ : Set (Vec d)} {i : ι} (h9 : 9 ≤ j i) (hk : j i < k) {x : Vec d}
    (hx : x ∈ euclideanClosedBall (p i) (2 * ρ i))
    (hS : x ∈ removalSupport p ρ j k S₀ (k - (j i + 1))) :
    i ∈ removalProcessed p ρ j k S₀ :=
  ⟨h9, hk, by
    change j i = k - (k - (j i + 1) + 1) ∧ _
    exact ⟨by omega, ⟨x, hx, hS⟩⟩⟩

/-- Before any removal, unprocessed balls below generation `k` miss the
seed. This is the first use of the rule in Section 8. -/
theorem disjoint_seed_unprocessed {p : ι → Vec d} {ρ : ι → ℝ} {j : ι → ℕ}
    {k : ℕ} {S₀ : Set (Vec d)} {i : ι} (hρ : 0 < ρ i)
    (h9 : 9 ≤ j i) (hk : j i < k) (hi : i ∉ removalProcessed p ρ j k S₀) :
    Disjoint (euclideanClosedBall (p i) (ρ i)) S₀ := by
  refine disjoint_left.mpr fun x hx hS => hi (processed_of_meets h9 hk (x := x) ?_ ?_)
  · exact euclideanClosedBall_mono hρ.le (by linarith only [hρ]) hx
  · exact removalSupport_mono p ρ j k S₀ (Nat.zero_le (k - (j i + 1))) hS

/-- Section 8. A processed double misses every
unprocessed core of a strictly lower generation. At equal generations the
same conclusion follows from disjointness of the open doubles. -/
theorem disjoint_double_unprocessed_le {p : ι → Vec d} {ρ : ι → ℝ} {j : ι → ℕ}
    {k : ℕ} {S₀ : Set (Vec d)} (hρ : ∀ i, 0 < ρ i)
    (h9 : ∀ i, 9 ≤ j i)
    (hdis : ∀ i l, i ≠ l → j i = j l →
      Disjoint (euclideanBall (p i) (2 * ρ i)) (euclideanBall (p l) (2 * ρ l)))
    {i l : ι} (hi : i ∈ removalProcessed p ρ j k S₀)
    (hl : l ∉ removalProcessed p ρ j k S₀) (hjl : j l ≤ j i) :
    Disjoint (euclideanBall (p i) (2 * ρ i)) (euclideanClosedBall (p l) (ρ l)) := by
  have hne : i ≠ l := fun h => hl (h ▸ hi)
  obtain ⟨_, hik, hhit⟩ := hi
  have hDb (m : ι) : euclideanClosedBall (p m) (ρ m) ⊆ euclideanBall (p m) (2 * ρ m) :=
    euclideanClosedBall_subset_euclideanBall (hρ m).le (by linarith only [hρ m])
  rcases hjl.lt_or_eq with hjlt | hjeq
  · refine disjoint_left.mpr fun x hx hx' => hl (processed_of_meets (h9 l) (hjlt.trans hik) (x := x) ?_ ?_)
    · exact euclideanClosedBall_mono (hρ l).le (by linarith only [hρ l]) hx'
    · have hm := removalSupport_mono p ρ j k S₀
      apply hm (show k - (j i + 1) + 1 ≤ k - (j l + 1) by omega)
      apply closedDouble_subset_support hhit
      exact euclideanBall_subset_euclideanClosedBall (p i) (2 * ρ i) hx
  · exact (hdis i l hne hjeq.symm).mono_right (hDb l)

/-- The geometry in Section 8 allows all unprocessed
balls to be included in the fixed zero region of the finite recursion.
On a processed double, this still removes exactly the older balls. -/
theorem inter_olderObstacle_processed {p : ι → Vec d} {ρ : ι → ℝ} {j : ι → ℕ}
    {k : ℕ} {S₀ : Set (Vec d)} (hρ : ∀ i, 0 < ρ i)
    (h9 : ∀ i, 9 ≤ j i)
    (hdis : ∀ i l, i ≠ l → j i = j l →
      Disjoint (euclideanBall (p i) (2 * ρ i)) (euclideanBall (p l) (2 * ρ l)))
    (i : removalProcessed p ρ j k S₀) :
    let P := removalProcessed p ρ j k S₀
    let D l := euclideanClosedBall (p l) (ρ l)
    let B := euclideanBall (p i) (2 * ρ i)
    let O := ⋃ l : {l // l ∉ P}, D l.val
    B ∩ olderObstacle (fun l : P => j l.val) (fun l => D l.val) O (j i) =
      B ∩ ⋃ l : {l // j i < j l}, D l.val := by
  classical
  dsimp only
  ext x
  refine and_congr_right fun hx => ?_
  simp only [olderObstacle, mem_union, mem_iUnion, Subtype.exists]
  constructor
  · rintro (⟨l, hl, hxl⟩ | ⟨l, _, hj, hxl⟩)
    · by_cases h : j i.val < j l
      · exact ⟨l, h, hxl⟩
      · exact False.elim (disjoint_left.mp
          (disjoint_double_unprocessed_le hρ h9 hdis i.property hl (le_of_not_gt h)) hx hxl)
    · exact ⟨l, hj, hxl⟩
  · rintro ⟨l, hl, hxl⟩
    by_cases hp : l ∈ removalProcessed p ρ j k S₀
    · exact Or.inr ⟨l, hp, hl, hxl⟩
    · exact Or.inl ⟨l, hp, hxl⟩

end IsotropicDrift.Foundations.Clearing
