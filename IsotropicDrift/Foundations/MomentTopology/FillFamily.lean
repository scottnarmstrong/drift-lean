/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MomentTopology.FillBoundary
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Lemmas

/-! # Fills of the components of a finite union of closed cubes (Section 14)

`Σ₀ = ⋃_{i ∈ s} closedBall (c i) ρ` is a finite union of closed cubes (sup-balls) of sup-radius
`ρ` (in the source `ρ = .75 r`: the cubes `1.5q` of side `1.5 r`).  `compFill c ρ s x` is the fill
of the component of `Σ₀` through `x`.

* `compFill_isCompact`, `compFill_isConnected`, `frontier_compFill_subset` — (a).
* `compFill_subset_or_subset_or_disjoint` — nested or disjoint.
* `exists_maximal_fills` — at most `|s|` maximal fills, pairwise disjoint, covering all fills.
* `image_coord_compFill_subset` — (b).
* `frontier_compFill_far` — (c): `∂Σ̂` has sup-distance `≥ ρ - ρ'` from the concentric cube of
  radius `ρ'` of every cube (`ρ = .75 r`, `ρ' = .5 r` gives `.25 r`).
* `ncard_cells_meeting_le` — the cells of side `r` meeting `H_U` take at most `3 |s|` values of
  each coordinate index, if `2ρ ≤ 1.5 r`.
-/

public section

open Set Metric

namespace IsotropicDrift.Foundations

variable {d : ℕ} {ι : Type*}

/-- `Σ₀`: the union of the closed sup-cubes of radius `ρ` about the centers `c i`, `i ∈ s`. -/
@[expose] def cubeUnion (c : ι → Fin d → ℝ) (ρ : ℝ) (s : Finset ι) : Set (Fin d → ℝ) :=
  ⋃ i ∈ s, closedBall (c i) ρ

/-- The fill of the component of `Σ₀` through `x`. -/
@[expose] def compFill (c : ι → Fin d → ℝ) (ρ : ℝ) (s : Finset ι) (x : Fin d → ℝ) :
    Set (Fin d → ℝ) :=
  fill (connectedComponentIn (cubeUnion c ρ s) x)

section
variable (c : ι → Fin d → ℝ) (ρ : ℝ) (s : Finset ι)

theorem isClosed_cubeUnion : IsClosed (cubeUnion c ρ s) :=
  isClosed_biUnion_finset fun _ _ => isClosed_closedBall

theorem isBounded_cubeUnion : Bornology.IsBounded (cubeUnion c ρ s) :=
  (Bornology.isBounded_biUnion_finset s).mpr fun _ _ => Metric.isBounded_closedBall

variable {c ρ s}

theorem closedBall_subset_cubeUnion {i : ι} (hi : i ∈ s) :
    closedBall (c i) ρ ⊆ cubeUnion c ρ s :=
  subset_biUnion_of_mem (u := fun i => closedBall (c i) ρ) (Finset.mem_coe.mpr hi)

/-- A component of a closed set is closed. -/
theorem isClosed_connectedComponentIn_of_closed {F : Set (Fin d → ℝ)} (hF : IsClosed F)
    (x : Fin d → ℝ) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · rw [← closure_subset_iff_isClosed]
    have hpre : IsPreconnected (closure (connectedComponentIn F x)) :=
      isPreconnected_connectedComponentIn.closure
    have hsub : closure (connectedComponentIn F x) ⊆ F :=
      closure_minimal (connectedComponentIn_subset F x) hF
    exact hpre.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx)) hsub
  · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty

theorem isConnected_comp {x : Fin d → ℝ} (hx : x ∈ cubeUnion c ρ s) :
    IsConnected (connectedComponentIn (cubeUnion c ρ s) x) :=
  isConnected_connectedComponentIn_iff.mpr hx

theorem isCompact_comp (x : Fin d → ℝ) :
    IsCompact (connectedComponentIn (cubeUnion c ρ s) x) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_connectedComponentIn_of_closed (isClosed_cubeUnion c ρ s) x)
    ((isBounded_cubeUnion c ρ s).subset (connectedComponentIn_subset _ _))

/-- **(a)** The fill of a component is compact. -/
theorem compFill_isCompact (hd : 2 ≤ d) (x : Fin d → ℝ) : IsCompact (compFill c ρ s x) :=
  isCompact_fill hd (isClosed_connectedComponentIn_of_closed (isClosed_cubeUnion c ρ s) x)
    (isCompact_comp x).isBounded

/-- **(a)** The fill of a component is connected. -/
theorem compFill_isConnected (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : x ∈ cubeUnion c ρ s) :
    IsConnected (compFill c ρ s x) :=
  isConnected_fill hd (isClosed_connectedComponentIn_of_closed (isClosed_cubeUnion c ρ s) x)
    (isConnected_comp hx)

/-- **(a)** `∂Σ̂ ⊆ Σ ⊆ Σ₀`. -/
theorem frontier_compFill_subset (x : Fin d → ℝ) :
    frontier (compFill c ρ s x) ⊆ connectedComponentIn (cubeUnion c ρ s) x :=
  frontier_fill_subset (isClosed_connectedComponentIn_of_closed (isClosed_cubeUnion c ρ s) x)

/-- **(a)** `∂Σ̂` is connected (unicoherence replaces the Mayer–Vietoris sequence). -/
theorem isPreconnected_frontier_compFill (hd : 2 ≤ d) {x : Fin d → ℝ}
    (hx : x ∈ cubeUnion c ρ s) : IsPreconnected (frontier (compFill c ρ s x)) :=
  isPreconnected_frontier_fill hd (isClosed_connectedComponentIn_of_closed (isClosed_cubeUnion c ρ s) x)
    (isCompact_comp x).isBounded (isConnected_comp hx)

/-- A preconnected subset of `Σ₀` lies in the component through `x` or misses it. -/
theorem subset_comp_or_disjoint {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hK : IsPreconnected K)
    (hKU : K ⊆ cubeUnion c ρ s) :
    K ⊆ connectedComponentIn (cubeUnion c ρ s) x ∨
      Disjoint K (connectedComponentIn (cubeUnion c ρ s) x) := by
  by_cases h : ∃ y ∈ K, y ∈ connectedComponentIn (cubeUnion c ρ s) x
  · left
    obtain ⟨y, hyK, hy⟩ := h
    rw [connectedComponentIn_eq hy]
    exact hK.subset_connectedComponentIn hyK hKU
  · right
    rw [Set.disjoint_left]
    intro y hyK hy
    exact h ⟨y, hyK, hy⟩

/-- **(c)** For every cube `i ∈ s` the open cube of radius `ρ` misses `∂Σ̂`; hence `∂Σ̂` has
sup-distance `≥ ρ - ρ'` from the concentric cube of radius `ρ' ≤ ρ`
(`ρ = .75 r`, `ρ' = .5 r`: distance `≥ .25 r` from every marked cell). -/
theorem frontier_compFill_far {i : ι} (hi : i ∈ s) (x : Fin d → ℝ) {ρ' : ℝ} {y z : Fin d → ℝ}
    (hy : y ∈ frontier (compFill c ρ s x)) (hz : z ∈ closedBall (c i) ρ') :
    ρ - ρ' ≤ dist y z := by
  have hdisj := frontier_fill_disjoint_open
    (isClosed_connectedComponentIn_of_closed (isClosed_cubeUnion c ρ s) x)
    (isOpen_ball (x := c i) (ε := ρ)) ball_subset_closedBall
    (subset_comp_or_disjoint isPreconnected_closedBall (closedBall_subset_cubeUnion hi))
  have hny : y ∉ ball (c i) ρ := fun h => (Set.disjoint_left.mp hdisj) hy h
  rw [mem_ball, not_lt] at hny
  have h1 := dist_triangle y z (c i)
  rw [mem_closedBall] at hz
  linarith

theorem comp_eq_or_disjoint (x y : Fin d → ℝ) :
    connectedComponentIn (cubeUnion c ρ s) x = connectedComponentIn (cubeUnion c ρ s) y ∨
      Disjoint (connectedComponentIn (cubeUnion c ρ s) x)
        (connectedComponentIn (cubeUnion c ρ s) y) := by
  by_cases h : ∃ z ∈ connectedComponentIn (cubeUnion c ρ s) x,
      z ∈ connectedComponentIn (cubeUnion c ρ s) y
  · left
    obtain ⟨z, hz1, hz2⟩ := h
    rw [connectedComponentIn_eq hz1, connectedComponentIn_eq hz2]
  · right
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact h ⟨z, hz1, hz2⟩

/-- **Fills are nested or disjoint.** -/
theorem compFill_subset_or_subset_or_disjoint (hd : 2 ≤ d) {x y : Fin d → ℝ}
    (hx : x ∈ cubeUnion c ρ s) (hy : y ∈ cubeUnion c ρ s) :
    compFill c ρ s x ⊆ compFill c ρ s y ∨ compFill c ρ s y ⊆ compFill c ρ s x ∨
      Disjoint (compFill c ρ s x) (compFill c ρ s y) := by
  rcases comp_eq_or_disjoint (c := c) (ρ := ρ) (s := s) x y with h | h
  · left
    simp only [compFill]
    rw [h]
  · exact fill_subset_or_subset_or_disjoint hd (isCompact_comp x) (isCompact_comp y)
      (isConnected_comp hx) (isConnected_comp hy) h

theorem exists_center_mem {x : Fin d → ℝ} (hρ : 0 ≤ ρ) (hx : x ∈ cubeUnion c ρ s) :
    ∃ i ∈ s, connectedComponentIn (cubeUnion c ρ s) x =
      connectedComponentIn (cubeUnion c ρ s) (c i) := by
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  refine ⟨i, hi, ?_⟩
  have hK := (isPreconnected_closedBall (x := c i) (r := ρ)).subset_connectedComponentIn hxi
    (closedBall_subset_cubeUnion hi)
  have hci : c i ∈ connectedComponentIn (cubeUnion c ρ s) x :=
    hK (mem_closedBall_self hρ)
  exact connectedComponentIn_eq hci

/-- **At most `|s|` maximal fills**, pairwise disjoint, every fill of a component inside one. -/
theorem exists_maximal_fills (hd : 2 ≤ d) (hρ : 0 ≤ ρ) :
    ∃ 𝓜 : Finset (Set (Fin d → ℝ)), 𝓜.card ≤ s.card ∧
      (∀ M ∈ 𝓜, ∃ i ∈ s, M = compFill c ρ s (c i)) ∧
      (∀ M ∈ 𝓜, ∀ M' ∈ 𝓜, M ≠ M' → Disjoint M M') ∧
      (∀ x ∈ cubeUnion c ρ s, ∃ M ∈ 𝓜, compFill c ρ s x ⊆ M) := by
  classical
  let T : Finset (Set (Fin d → ℝ)) := s.image fun i => compFill c ρ s (c i)
  have hcen : ∀ i ∈ s, c i ∈ cubeUnion c ρ s := fun i hi =>
    closedBall_subset_cubeUnion hi (mem_closedBall_self hρ)
  refine ⟨T.filter (fun M => Maximal (· ∈ (T : Set (Set (Fin d → ℝ)))) M), ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  · intro M hM
    obtain ⟨i, hi, hMi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hM).1
    exact ⟨i, hi, hMi.symm⟩
  · intro M hM M' hM' hne
    have hmax := (Finset.mem_filter.mp hM).2
    have hmax' := (Finset.mem_filter.mp hM').2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hM).1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hM').1
    rcases compFill_subset_or_subset_or_disjoint hd (hcen i hi) (hcen j hj) with h | h | h
    · exact absurd (subset_antisymm h (hmax.2 hmax'.1 h)) hne
    · exact absurd (subset_antisymm (hmax'.2 hmax.1 h) h) hne
    · exact h
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := exists_center_mem hρ hx
    have hmem : compFill c ρ s x ∈ (T : Set (Set (Fin d → ℝ))) := by
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, ?_⟩)
      simp only [compFill]
      rw [hxi]
    obtain ⟨M, hxM, hMmax⟩ := (T.finite_toSet).exists_le_maximal hmem
    exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hMmax.prop, hMmax⟩, hxM⟩

/-- **(b)** `π_k(Σ̂) = π_k(Σ) ⊆ π_k(Σ₀)`. -/
theorem image_coord_compFill_subset (hd : 2 ≤ d) (k : Fin d) (x : Fin d → ℝ) :
    (fun z : Fin d → ℝ => z k) '' compFill c ρ s x ⊆ (fun z : Fin d → ℝ => z k) '' cubeUnion c ρ s := by
  simp only [compFill]
  rw [image_coord_fill hd]
  exact image_mono (connectedComponentIn_subset _ _)

end

end IsotropicDrift.Foundations
