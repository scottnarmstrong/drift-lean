/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFill
import PDEFoundation.Geometry.EuclideanBall.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Bases

/-!
# Components and finite overlap paths

Components of a union of open balls are the unions of the
overlap-graph components. For finite measurable families the
overlap reachability tests are Borel.
-/

public section

open Set MeasureTheory PDE

namespace IsotropicDrift.Construction

private theorem component_eq_union_of_routes {X J : Type*} [TopologicalSpace X]
    (B : J → Set X) (c : J → X)
    (ho : ∀ i, IsOpen (B i)) (hp : ∀ i, IsPreconnected (B i)) (hc : ∀ i, c i ∈ B i)
    (i : J) :
    connectedComponentIn (⋃ j, B j) (c i) =
      ⋃ j : J, ⋃ (_ : Relation.ReflTransGen (fun k l => (B k ∩ B l).Nonempty) i j), B j := by
  let R := Relation.ReflTransGen (fun k l => (B k ∩ B l).Nonempty) i
  let W := ⋃ j : J, ⋃ (_ : R j), B j
  let V := ⋃ j : J, ⋃ (_ : ¬ R j), B j
  let C := connectedComponentIn (⋃ j, B j) (c i)
  have hcC : c i ∈ C := mem_connectedComponentIn (mem_iUnion.mpr ⟨i, hc i⟩)
  have hB (j : J) : B j ⊆ ⋃ j, B j := subset_iUnion B j
  have hRW (j : J) (h : R j) : B j ⊆ C := by
    induction h with
    | refl => exact (hp i).subset_connectedComponentIn (hc i) (hB i)
    | @tail j k hj hjk ih =>
      obtain ⟨x, hxj, hxk⟩ := hjk
      change B k ⊆ connectedComponentIn (⋃ j, B j) (c i)
      rw [connectedComponentIn_eq (ih hxj)]
      exact (hp k).subset_connectedComponentIn hxk (hB k)
  have hWC : W ⊆ C := iUnion₂_subset hRW
  have hDisj : Disjoint W V := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hy
    exact hk (hj.tail ⟨x, hxj, hxk⟩)
  have hCover : C ⊆ W ∪ V := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (connectedComponentIn_subset _ _ hx)
    by_cases hr : R j
    · exact Or.inl (mem_iUnion₂.mpr ⟨j, hr, hj⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, hr, hj⟩)
  have hmeet : (C ∩ W).Nonempty := ⟨c i, hcC, mem_iUnion₂.mpr ⟨i, .refl, hc i⟩⟩
  exact Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j)
      (isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j) hDisj hCover hmeet) hWC

/-- In a union of positive-radius sampling balls, center membership in a
component is exactly reachability along overlapping sampling balls. -/
theorem fill_samplingBall_center_mem_component_iff {d : ℕ} {J : Type*}
    (c : J → Vec d) (r : J → ℝ) (hr : ∀ i, 0 < r i) (i j : J) :
    c j ∈ connectedComponentIn (⋃ k, eBall (c k) (r k)) (c i) ↔
      Relation.ReflTransGen (fun k l => (eBall (c k) (r k) ∩ eBall (c l) (r l)).Nonempty) i j := by
  let B := fun k => eBall (c k) (r k)
  have hE (k : J) : B k = euclideanBall (c k) (r k) := by
    ext x
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (hr k)).symm
  have ho : ∀ k, IsOpen (B k) := fun k => hE k ▸ isOpen_euclideanBall _ _
  have hp : ∀ k, IsPreconnected (B k) := fun k => hE k ▸ (convex_euclideanBall _ _).isPreconnected
  have hc : ∀ k, c k ∈ B k := fun k => hE k ▸ center_mem_euclideanBall _ (hr k)
  change c j ∈ connectedComponentIn (⋃ k, B k) (c i) ↔ _
  rw [component_eq_union_of_routes B c ho hp hc i]
  constructor
  · intro h
    obtain ⟨k, hk, hj⟩ := mem_iUnion₂.mp h
    exact hk.tail ⟨c j, hj, hc j⟩
  · intro h
    exact mem_iUnion₂.mpr ⟨j, h, hc j⟩

private def fill_routeAtMost {J : Type*} (R : J → J → Prop) : ℕ → J → J → Prop
  | 0, i, j => i = j
  | n + 1, i, j => fill_routeAtMost R n i j ∨ ∃ k, fill_routeAtMost R n i k ∧ R k j

private theorem fill_reachable_iff_exists_length {J : Type*} {R : J → J → Prop} {i j : J} :
    Relation.ReflTransGen R i j ↔ ∃ n, fill_routeAtMost R n i j := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail j k h hjk ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr ⟨j, hn, hjk⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing j with
    | zero =>
      change i = j at hn
      subst j
      exact .refl
    | succ n ih =>
      rcases hn with h | ⟨k, h, hk⟩
      · exact ih h
      · exact (ih h).tail hk

/-- Reachability through a measurable countable family of adjacency tests
is measurable in the parameter. -/
theorem measurableSet_fill_reachable {X J : Type*} [MeasurableSpace X] [Countable J]
    (R : X → J → J → Prop) (hR : ∀ i j, MeasurableSet {a | R a i j}) (i j : J) :
    MeasurableSet {a | Relation.ReflTransGen (R a) i j} := by
  have h (n : ℕ) (j : J) : MeasurableSet {a | fill_routeAtMost (R a) n i j} := by
    induction n generalizing j with
    | zero =>
      by_cases hj : i = j <;> simp only [fill_routeAtMost, hj, ofPred_true, ofPred_false,
        MeasurableSet.univ, MeasurableSet.empty]
    | succ n ih =>
      have he : {a | fill_routeAtMost (R a) (n + 1) i j} =
          {a | fill_routeAtMost (R a) n i j} ∪ ⋃ k : J,
            ({a | fill_routeAtMost (R a) n i k} ∩ {a | R a k j}) := by
        ext a
        simp only [fill_routeAtMost, mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff]
      rw [he]
      exact (ih j).union (MeasurableSet.iUnion fun k => (ih k).inter (hR k j))
  have he : {a | Relation.ReflTransGen (R a) i j} = ⋃ n : ℕ, {a | fill_routeAtMost (R a) n i j} := by
    ext a
    simpa only [mem_ofPred_eq, mem_iUnion] using
      (fill_reachable_iff_exists_length (R := R a) (i := i) (j := j))
  rw [he]
  exact MeasurableSet.iUnion fun n => h n j

/-- Two open sampling balls with measurable center and radius data
intersect on a measurable parameter set. -/
theorem measurableSet_fill_eBall_overlap {d : ℕ} {X : Type*} [MeasurableSpace X]
    (c c' : X → Vec d) (r r' : X → ℝ) (hc : Measurable c) (hc' : Measurable c')
    (hr : Measurable r) (hr' : Measurable r') :
    MeasurableSet {a | (eBall (c a) (r a) ∩ eBall (c' a) (r' a)).Nonempty} := by
  obtain ⟨S, hS, hDense⟩ := TopologicalSpace.exists_countable_dense (α := Vec d)
  let : Countable S := hS
  have he : {a | (eBall (c a) (r a) ∩ eBall (c' a) (r' a)).Nonempty} =
      ⋃ x : S, {a | x.val ∈ eBall (c a) (r a)} ∩ {a | x.val ∈ eBall (c' a) (r' a)} := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      have ho (y : Vec d) (t : ℝ) : IsOpen (eBall y t) :=
        isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
      obtain ⟨x, hx, hxs⟩ := hDense.exists_mem_open ((ho _ _).inter (ho _ _)) h
      exact ⟨⟨x, hx⟩, hxs⟩
    · rintro ⟨x, hx⟩
      exact ⟨x.val, hx⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro x
  exact (measurableSet_lt (continuous_vecEuclideanNorm.measurable.comp (measurable_const.sub hc)) hr).inter
    (measurableSet_lt (continuous_vecEuclideanNorm.measurable.comp (measurable_const.sub hc')) hr')

end IsotropicDrift.Construction

end
