/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomTopo.Box
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # Box hulls of marked cubes (replacement of the fills of Section 14). For `r > 0`, centres `c : ι → Vec d` and a finite set `s` of marked indices, the
cube `1.5 q_i` is the closed sup-norm ball of radius `3 r / 4` about `c i` (side `1.5 r`).
A *group* `G ⊆ s` has the bounding box `boxHull r c G = Icc (boxLo r c G) (boxHi r c G)` of the
cubes `1.5 q_i`, `i ∈ G`.

**Merging.** Start from singleton groups and merge two groups whenever their bounding boxes meet.
The process stops (the number of groups decreases) at a partition `𝒢` of `s` into groups with
pairwise disjoint bounding boxes. A merge of groups whose boxes meet adds side lengths at most,
so every side of the box of `G` is at most `1.5 r |G|` (this is property (b) of Section 14).

`exists_isBoxHulls` is the existence theorem; all later properties are derived from
`IsBoxHulls`.
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations

variable {ι : Type*} {d : ℕ}

/-- Lower corner of the bounding box of the cubes `1.5 q_i`, `i ∈ G` (centres `c i`, side `1.5 r`). -/
@[expose] noncomputable def boxLo (r : ℝ) (c : ι → Vec d) (G : Finset ι) : Vec d :=
  fun k => sInf ((fun i => c i k - 3 * r / 4) '' (G : Set ι))

/-- Upper corner of the bounding box of the cubes `1.5 q_i`, `i ∈ G`. -/
@[expose] noncomputable def boxHi (r : ℝ) (c : ι → Vec d) (G : Finset ι) : Vec d :=
  fun k => sSup ((fun i => c i k + 3 * r / 4) '' (G : Set ι))

/-- The bounding box of the cubes `1.5 q_i`, `i ∈ G`. -/
@[expose] noncomputable def boxHull (r : ℝ) (c : ι → Vec d) (G : Finset ι) : Set (Vec d) :=
  Icc (boxLo r c G) (boxHi r c G)

/-- The closed cube `1.5 q` of side `1.5 r` about `x`. -/
@[expose] def cube15 (r : ℝ) (x : Vec d) : Set (Vec d) := Metric.closedBall x (3 * r / 4)

theorem boxLo_le {r : ℝ} {c : ι → Vec d} {G : Finset ι} {i : ι} (hi : i ∈ G) (k : Fin d) :
    boxLo r c G k ≤ c i k - 3 * r / 4 :=
  csInf_le ((G.finite_toSet.image _).bddBelow) ⟨i, hi, rfl⟩

theorem le_boxHi {r : ℝ} {c : ι → Vec d} {G : Finset ι} {i : ι} (hi : i ∈ G) (k : Fin d) :
    c i k + 3 * r / 4 ≤ boxHi r c G k :=
  le_csSup ((G.finite_toSet.image _).bddAbove) ⟨i, hi, rfl⟩

theorem cube15_subset_boxHull {r : ℝ} {c : ι → Vec d} {G : Finset ι} {i : ι} (hi : i ∈ G) :
    cube15 r (c i) ⊆ boxHull r c G := by
  intro x hx
  have hx' : ∀ k, |x k - c i k| ≤ 3 * r / 4 := fun k => by
    have := (dist_le_pi_dist x (c i) k).trans (Metric.mem_closedBall.mp hx)
    simpa [Real.dist_eq] using this
  exact ⟨fun k => (boxLo_le hi k).trans (by linarith [(abs_le.mp (hx' k)).1]),
    fun k => (by linarith [(abs_le.mp (hx' k)).2] : x k ≤ c i k + 3 * r / 4).trans (le_boxHi hi k)⟩

theorem boxHi_sub_boxLo_ge {r : ℝ} {c : ι → Vec d} {G : Finset ι} (hG : G.Nonempty) (k : Fin d) :
    3 * r / 2 ≤ boxHi r c G k - boxLo r c G k := by
  obtain ⟨i, hi⟩ := hG
  linarith [boxLo_le (r := r) (c := c) hi k, le_boxHi (r := r) (c := c) hi k]

theorem boxLo_union {r : ℝ} {c : ι → Vec d} [DecidableEq ι] {G G' : Finset ι} (hG : G.Nonempty)
    (hG' : G'.Nonempty) (k : Fin d) :
    boxLo r c (G ∪ G') k = min (boxLo r c G k) (boxLo r c G' k) := by
  simp only [boxLo, Finset.coe_union, Set.image_union]
  exact csInf_union ((G.finite_toSet.image _).bddBelow) ((Finset.coe_nonempty.mpr hG).image _)
    ((G'.finite_toSet.image _).bddBelow) ((Finset.coe_nonempty.mpr hG').image _)

theorem boxHi_union {r : ℝ} {c : ι → Vec d} [DecidableEq ι] {G G' : Finset ι} (hG : G.Nonempty)
    (hG' : G'.Nonempty) (k : Fin d) :
    boxHi r c (G ∪ G') k = max (boxHi r c G k) (boxHi r c G' k) := by
  simp only [boxHi, Finset.coe_union, Set.image_union]
  exact csSup_union ((G.finite_toSet.image _).bddAbove) ((Finset.coe_nonempty.mpr hG).image _)
    ((G'.finite_toSet.image _).bddAbove) ((Finset.coe_nonempty.mpr hG').image _)

theorem boxLo_singleton (r : ℝ) (c : ι → Vec d) (i : ι) (k : Fin d) :
    boxLo r c {i} k = c i k - 3 * r / 4 := by
  simp [boxLo]

theorem boxHi_singleton (r : ℝ) (c : ι → Vec d) (i : ι) (k : Fin d) :
    boxHi r c {i} k = c i k + 3 * r / 4 := by
  simp [boxHi]

end IsotropicDrift.Foundations
