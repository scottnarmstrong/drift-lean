/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import Mathlib.Topology.Connected.Basic
import Mathlib.Logic.Relation

/-! # A connected set covered by open balls has a connected overlap graph

Section 9: "Let `(z_i)` be a maximal family in `S` with `|z_i - z_j| ≥ ℓ/4`; … The balls
`B_{ℓ/4}(z_i)` cover `S`, so, `S` being connected, the graph joining `z_i` and `z_j` when
`|z_i - z_j| < ℓ/2` is connected."

`reflTransGen_of_preconnected_cover` is the abstract statement (open sets `U i`, adjacency whenever
two of them meet); `euclid_cover_graph_connected` is the case of Euclidean balls of radius `e`
about points `t` (adjacency `|a - b| < 2 e`). A maximal separated net with its cardinality bound
is `exists_finite_separated_ball_cover` (GeomCount).
-/

public section

open Set PDE

namespace IsotropicDrift.Foundations

/-- If a preconnected set `S` is covered by the open sets `U i`, `i ∈ T`, each meeting `S`, and `R`
holds for every pair of meeting sets, then any two indices of `T` are linked by a chain in `T` of
`R`-related consecutive indices. -/
theorem reflTransGen_of_preconnected_cover {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {ι : Type*} (T : Set ι) (U : ι → Set X) (hU : ∀ i ∈ T, IsOpen (U i))
    (hcov : S ⊆ ⋃ i ∈ T, U i) (hmeet : ∀ i ∈ T, (S ∩ U i).Nonempty) (R : ι → ι → Prop)
    (hR : ∀ i ∈ T, ∀ j ∈ T, (U i ∩ U j).Nonempty → R i j) :
    ∀ i ∈ T, ∀ j ∈ T, Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ R a b) i j := by
  intro i hi
  set Z : Set ι := {j | j ∈ T ∧ Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ R a b) i j}
    with hZ
  have hiZ : i ∈ Z := ⟨hi, Relation.ReflTransGen.refl⟩
  have hopen1 : IsOpen (⋃ j ∈ Z, U j) := isOpen_biUnion fun j hj => hU j hj.1
  have hopen2 : IsOpen (⋃ j ∈ T \ Z, U j) := isOpen_biUnion fun j hj => hU j hj.1
  intro j hj
  by_contra hjn
  have hjZ : j ∈ T \ Z := ⟨hj, fun h => hjn h.2⟩
  have hsub : S ⊆ (⋃ j ∈ Z, U j) ∪ ⋃ j ∈ T \ Z, U j := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hcov hx)
    by_cases hkZ : k ∈ Z
    · exact Or.inl (mem_iUnion₂.mpr ⟨k, hkZ, hxk⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k, ⟨hk, hkZ⟩, hxk⟩)
  obtain ⟨x, hxS, hx1, hx2⟩ := hS _ _ hopen1 hopen2 hsub
    (by
      obtain ⟨x, hx, hxU⟩ := hmeet i hi
      exact ⟨x, hx, mem_iUnion₂.mpr ⟨i, hiZ, hxU⟩⟩)
    (by
      obtain ⟨x, hx, hxU⟩ := hmeet j hj
      exact ⟨x, hx, mem_iUnion₂.mpr ⟨j, hjZ, hxU⟩⟩)
  obtain ⟨k, hkZ, hxk⟩ := mem_iUnion₂.mp hx1
  obtain ⟨l, hlZ, hxl⟩ := mem_iUnion₂.mp hx2
  have hkl := hR k hkZ.1 l hlZ.1 ⟨x, hxk, hxl⟩
  exact hlZ.2 ⟨hlZ.1, hkZ.2.tail ⟨hkZ.1, hlZ.1, hkl⟩⟩

/-- Section 9: a connected set covered by the Euclidean balls `B_e(y)`, `y ∈ t`, each meeting it
(e.g. `t ⊆ S`), has a connected graph on `t` (adjacency `|a - b| < 2e`). -/
theorem euclid_cover_graph_connected {d : ℕ} {S : Set (Vec d)} (hS : IsPreconnected S) {e : ℝ}
    (he : 0 < e) (t : Set (Vec d)) (hcov : S ⊆ ⋃ y ∈ t, euclideanBall y e)
    (hmeet : ∀ y ∈ t, (S ∩ euclideanBall y e).Nonempty) :
    ∀ a ∈ t, ∀ b ∈ t,
      Relation.ReflTransGen (fun a b => a ∈ t ∧ b ∈ t ∧ vecEuclideanNorm (a - b) < 2 * e) a b := by
  refine reflTransGen_of_preconnected_cover hS t (fun y => euclideanBall y e)
    (fun y _ => isOpen_euclideanBall y e) hcov hmeet _ ?_
  intro a _ b _ ⟨x, hxa, hxb⟩
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt he] at hxa hxb
  have h1 : a - b = (a - x) + (x - b) := by abel
  rw [h1]
  calc vecEuclideanNorm ((a - x) + (x - b)) ≤ vecEuclideanNorm (a - x) + vecEuclideanNorm (x - b) :=
        vecEuclideanNorm_add_le _ _
    _ < 2 * e := by
        rw [vecEuclideanNorm_sub_comm a x]
        linarith

end IsotropicDrift.Foundations
