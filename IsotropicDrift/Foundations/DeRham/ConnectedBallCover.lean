/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Topology.Connected.Basic

/-!
# Finite ball covers inside a connected overlap

For the skew-potential construction the scalar cutoff error on a compact subset of a connected
open overlap can be handled using finitely many balls with nonempty
intersections, even without the common-core geometry of Section 4.
-/

public section

open Set Filter
open scoped Topology

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- A finite union assembled by joining round balls and smaller unions
through nonempty intersections. -/
inductive ConnectedBallUnion {d : ℕ} : Set (Vec d) → Prop
  | ball (c : Vec d) {R : ℝ} (hR : 0 < R) : ConnectedBallUnion (euclideanBall c R)
  | union {A B : Set (Vec d)} (hA : ConnectedBallUnion A) (hB : ConnectedBallUnion B)
      (hAB : (A ∩ B).Nonempty) : ConnectedBallUnion (A ∪ B)

/-- A finite union assembled from open balls is open. -/
theorem ConnectedBallUnion.isOpen {d : ℕ} {U : Set (Vec d)} (hU : ConnectedBallUnion U) : IsOpen U := by
  induction hU with
  | ball c hR => exact isOpen_euclideanBall c _
  | union hA hB hAB ihA ihB => exact ihA.union ihB

private theorem exists_round_neighborhood {d : ℕ} {W : Set (Vec d)} (hW : IsOpen W)
    {x : Vec d} (hx : x ∈ W) :
    ∃ r : ℝ, 0 < r ∧ euclideanBall x r ⊆ W := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds hx)
  exact ⟨r, hr, (euclideanBall_subset_supBall hr).trans hsub⟩

private theorem exists_connectedBallUnion_per_point {d : ℕ} {W : Set (Vec d)}
    (hWo : IsOpen W) (hW : IsPreconnected W) {x₀ : Vec d} (hx₀ : x₀ ∈ W) :
    ∀ x ∈ W, ∃ U : Set (Vec d), ConnectedBallUnion U ∧ U ⊆ W ∧ x₀ ∈ U ∧ x ∈ U := by
  let S : Set (Vec d) := {x | ∃ U : Set (Vec d), ConnectedBallUnion U ∧ U ⊆ W ∧ x₀ ∈ U ∧ x ∈ U}
  have hS : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨U, hU, hUW, hU₀, hxU⟩
    exact Filter.mem_of_superset (hU.isOpen.mem_nhds hxU) fun y hy =>
      ⟨U, hU, hUW, hU₀, hy⟩
  let T := W \ S
  have hT : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hxW, hxS⟩
    obtain ⟨r, hr, hBW⟩ := exists_round_neighborhood hWo hxW
    have hxB := center_mem_euclideanBall x hr
    apply Filter.mem_of_superset ((isOpen_euclideanBall x r).mem_nhds hxB)
    intro y hyB
    refine ⟨hBW hyB, ?_⟩
    rintro ⟨U, hU, hUW, hU₀, hyU⟩
    exact hxS ⟨U ∪ euclideanBall x r, hU.union (.ball x hr) ⟨y, hyU, hyB⟩,
      union_subset hUW hBW, Or.inl hU₀, Or.inr hxB⟩
  obtain ⟨r, hr, hBW⟩ := exists_round_neighborhood hWo hx₀
  have hB₀ := center_mem_euclideanBall x₀ hr
  have hx₀S : x₀ ∈ S := ⟨euclideanBall x₀ r, .ball x₀ hr, hBW, hB₀, hB₀⟩
  have hdis : Disjoint S T := disjoint_sdiff_right
  have hall : W ⊆ S ∪ T := fun x hx => by
    by_cases hs : x ∈ S
    · exact Or.inl hs
    · exact Or.inr ⟨hx, hs⟩
  exact hW.subset_left_of_subset_union hS hT hdis hall ⟨x₀, hx₀, hx₀S⟩

/-- Every compact subset of a nonempty preconnected open set is covered
by a finite connected union of round balls lying inside that set. -/
theorem exists_connectedBallUnion_between_compact_open {d : ℕ} {K W : Set (Vec d)}
    (hK : IsCompact K) (hKW : K ⊆ W) (hWo : IsOpen W) (hW : IsPreconnected W)
    (hWn : W.Nonempty) :
    ∃ U : Set (Vec d), ConnectedBallUnion U ∧ K ⊆ U ∧ U ⊆ W := by
  classical
  obtain ⟨x₀, hx₀⟩ := hWn
  obtain ⟨r, hr, hBW⟩ := exists_round_neighborhood hWo hx₀
  let B := euclideanBall x₀ r
  have hxB : x₀ ∈ B := center_mem_euclideanBall x₀ hr
  have hB : ConnectedBallUnion B := .ball x₀ hr
  have hex (x : K) := exists_connectedBallUnion_per_point hWo hW hx₀ x (hKW x.property)
  choose U hU hUW hUx₀ hUx using hex
  have hCov : K ⊆ ⋃ x, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hUx ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U (fun x => (hU x).isOpen) hCov
  have hfinite (t : Finset K) :
      ∃ V : Set (Vec d), ConnectedBallUnion V ∧ x₀ ∈ V ∧ (⋃ x ∈ t, U x) ⊆ V ∧ V ⊆ W := by
    induction t using Finset.induction_on with
    | empty => exact ⟨B, hB, hxB, by simp, hBW⟩
    | insert x t hx ih =>
      obtain ⟨V, hV, hV₀, ht, hVW⟩ := ih
      refine ⟨U x ∪ V, (hU x).union hV ⟨x₀, hUx₀ x, hV₀⟩, Or.inr hV₀, ?_,
        union_subset (hUW x) hVW⟩
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      exact union_subset_union subset_rfl ht
  obtain ⟨V, hV, _, hVs, hVW⟩ := hfinite s
  exact ⟨V, hV, hs.trans hVs, hVW⟩

end IsotropicDrift.Foundations.DeRham
