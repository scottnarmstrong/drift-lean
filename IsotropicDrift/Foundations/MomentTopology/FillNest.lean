/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MomentTopology.Fill
import Mathlib.Analysis.Convex.Topology

/-! # Fills are nested or disjoint; coordinate projections of fills (Section 14)

"Two fills are nested or disjoint, since a connected set that misses `Σ` lies in `Σ̂` or in its
complement." (`fill_subset_or_subset_or_disjoint`)

"(b) `π_k(Σ̂) = π_k(Σ)` for every coordinate projection `π_k`, because a hyperplane `{x_k = c}`
that misses `Σ` is connected and unbounded." (`image_coord_fill`)

Also the abstract form of (c): a closed ball that is contained in or disjoint from `Σ` has its
interior disjoint from `∂Σ̂` (`frontier_fill_disjoint_open`).
-/

public section

open Set

namespace IsotropicDrift.Foundations

variable {d : ℕ}

private theorem exists_common_bound {S S' : Set (Fin d → ℝ)} (hS : Bornology.IsBounded S)
    (hS' : Bornology.IsBounded S') :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (∀ x ∈ S, ‖x‖ ≤ ρ) ∧ ∀ x ∈ S', ‖x‖ ≤ ρ := by
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp hS
  obtain ⟨C', hC'⟩ := (isBounded_iff_forall_norm_le).mp hS'
  exact ⟨max (max C C') 0, le_max_right _ _,
    fun x hx => le_trans (hC x hx) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun x hx => le_trans (hC' x hx) (le_trans (le_max_right _ _) (le_max_left _ _))⟩

/-- If `S' ⊆ fill S` then `fill S' ⊆ fill S`. -/
theorem fill_subset_fill_of_subset (hd : 2 ≤ d) {S S' : Set (Fin d → ℝ)}
    (hS : Bornology.IsBounded S) (hS' : Bornology.IsBounded S') (h : S' ⊆ fill S) :
    fill S' ⊆ fill S := by
  obtain ⟨ρ, hρ, hSρ, hS'ρ⟩ := exists_common_bound hS hS'
  obtain ⟨w, hw⟩ := exists_norm_gt (d := d) (by omega) ρ
  rw [fill, fill, compl_subset_compl]
  rw [fillOuter_eq_component hd hρ hS'ρ hw]
  refine (isPreconnected_fillOuter hd hS).subset_connectedComponentIn ?_ ?_
  · rw [fillOuter_eq_component hd hρ hSρ hw]
    exact mem_connectedComponentIn (fun hwS => absurd (hSρ w hwS) (not_le.mpr hw))
  · intro x hx hx'
    exact h hx' hx

/-- A connected set missing `S` lies in `fill S` or in the exterior of `S`. -/
theorem subset_fill_or_disjoint {S S' : Set (Fin d → ℝ)} (hS' : IsPreconnected S')
    (hdisj : Disjoint S' S) : S' ⊆ fill S ∨ Disjoint S' (fill S) := by
  by_cases h : ∃ x ∈ S', x ∈ fill S
  · left
    obtain ⟨x, hxS', hx⟩ := h
    have hxS : x ∉ S := fun hxS => (Set.disjoint_left.mp hdisj) hxS' hxS
    have hb : Bornology.IsBounded (connectedComponentIn Sᶜ x) := by
      rcases mem_fill_iff.mp hx with h | h
      · exact absurd h hxS
      · exact h
    have hsub : S' ⊆ connectedComponentIn Sᶜ x :=
      hS'.subset_connectedComponentIn hxS' (fun y hy hyS => (Set.disjoint_left.mp hdisj) hy hyS)
    intro y hy
    rw [mem_fill_iff]
    right
    rw [← connectedComponentIn_eq (hsub hy)]
    exact hb
  · right
    rw [Set.disjoint_left]
    intro x hxS' hx
    exact h ⟨x, hxS', hx⟩

/-- **Fills are nested or disjoint.** For disjoint compact connected sets `S`, `S'`. -/
theorem fill_subset_or_subset_or_disjoint (hd : 2 ≤ d) {S S' : Set (Fin d → ℝ)}
    (hS : IsCompact S) (hS' : IsCompact S') (hSc : IsConnected S) (hSc' : IsConnected S')
    (hdisj : Disjoint S S') :
    fill S ⊆ fill S' ∨ fill S' ⊆ fill S ∨ Disjoint (fill S) (fill S') := by
  have hSb := hS.isBounded
  have hSb' := hS'.isBounded
  rcases subset_fill_or_disjoint hSc'.isPreconnected hdisj.symm with h1 | h1
  · exact Or.inr (Or.inl (fill_subset_fill_of_subset hd hSb hSb' h1))
  rcases subset_fill_or_disjoint hSc.isPreconnected hdisj with h2 | h2
  · exact Or.inl (fill_subset_fill_of_subset hd hSb' hSb h2)
  right; right
  rw [Set.disjoint_left]
  intro x hx hx'
  have hxS' : x ∉ S' := fun h => (Set.disjoint_left.mp h1) h hx
  have hb : Bornology.IsBounded (connectedComponentIn S'ᶜ x) := by
    rcases mem_fill_iff.mp hx' with h | h
    · exact absurd h hxS'
    · exact h
  have hsub : fill S ⊆ connectedComponentIn S'ᶜ x :=
    (isPreconnected_fill hd hS.isClosed hSc).subset_connectedComponentIn hx
      (fun y hy hyS' => (Set.disjoint_left.mp h1) hyS' hy)
  obtain ⟨s0, hs0⟩ := hSc.nonempty
  have : s0 ∈ fill S' := component_subset_fill hb (hsub (subset_fill S hs0))
  exact (Set.disjoint_left.mp h2) hs0 this

/-- **(b)** `π_k(Σ̂) = π_k(Σ)`: the hyperplane `{x_k = c}` is connected and unbounded. -/
theorem image_coord_fill (hd : 2 ≤ d) {S : Set (Fin d → ℝ)} (k : Fin d) :
    (fun x : Fin d → ℝ => x k) '' fill S = (fun x : Fin d → ℝ => x k) '' S := by
  classical
  refine Subset.antisymm ?_ (image_mono (subset_fill S))
  rintro c ⟨x, hx, rfl⟩
  by_contra hc
  have hmiss : {y : Fin d → ℝ | y k = x k} ⊆ Sᶜ := fun y hy hyS => hc ⟨y, hyS, hy⟩
  have hconv : Convex ℝ {y : Fin d → ℝ | y k = x k} := by
    have h : IsLinearMap ℝ (fun y : Fin d → ℝ => y k) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact (convex_singleton (x k)).is_linear_preimage h
  have hsub : {y : Fin d → ℝ | y k = x k} ⊆ connectedComponentIn Sᶜ x :=
    hconv.isPreconnected.subset_connectedComponentIn (F := Sᶜ) (rfl : x k = x k) hmiss
  have hxS : x ∉ S := fun h => hc ⟨x, h, rfl⟩
  have hb : Bornology.IsBounded (connectedComponentIn Sᶜ x) := by
    rcases mem_fill_iff.mp hx with h | h
    · exact absurd h hxS
    · exact h
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp hb
  obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ k := by
    by_contra hcon
    push Not at hcon
    have h0 : (⟨0, by omega⟩ : Fin d) = k := hcon _
    have h1 : (⟨1, by omega⟩ : Fin d) = k := hcon _
    have := h0.trans h1.symm
    simp [Fin.ext_iff] at this
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = |C| + |x k| + 1 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hy : (Pi.single j t + Pi.single k (x k) : Fin d → ℝ) ∈ {y : Fin d → ℝ | y k = x k} := by
    simp [Pi.single_eq_of_ne' hj]
  have h1 := hC _ (hsub hy)
  have h2 := norm_le_pi_norm (Pi.single j t + Pi.single k (x k) : Fin d → ℝ) j
  simp only [Pi.add_apply, Pi.single_eq_same, Real.norm_eq_abs] at h2
  rw [Pi.single_eq_of_ne hj, add_zero, abs_of_nonneg ht0] at h2
  linarith [le_abs_self C, abs_nonneg (x k)]

/-- **(c), abstract form.** If an open set `O` lies in a set `K` that is contained in `S` or
disjoint from `S`, then `O` misses `∂Σ̂`. -/
theorem frontier_fill_disjoint_open {S K O : Set (Fin d → ℝ)} (hS : IsClosed S) (hO : IsOpen O)
    (hOK : O ⊆ K) (hK : K ⊆ S ∨ Disjoint K S) : Disjoint (frontier (fill S)) O := by
  rcases hK with h | h
  · rw [Set.disjoint_left]
    intro x hx hxO
    have : O ⊆ interior (fill S) := interior_maximal ((hOK.trans h).trans (subset_fill S)) hO
    exact ((isClosed_fill hS).frontier_eq ▸ hx).2 (this hxO)
  · rw [Set.disjoint_left]
    intro x hx hxO
    exact (Set.disjoint_left.mp h) (hOK hxO) (frontier_fill_subset hS hx)

end IsotropicDrift.Foundations
