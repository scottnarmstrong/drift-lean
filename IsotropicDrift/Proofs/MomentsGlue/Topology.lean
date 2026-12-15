/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MomentTopology.FillShell
public import IsotropicDrift.Foundations.MomentTopology.FillCover
public import IsotropicDrift.Proofs.Moments2.Cells
public import IsotropicDrift.Proofs.Moments5.IntervalVol
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The topology input of the sparse comparison (Section 14)

For the marked cells `q ∈ M` of level `h` meeting `4U` (a finite set of lattice indices, `m = |M|`),
`Σ₀` is the union of the closed cubes `1.5 q = closedBall (r • q) (3r/4)`. The module `MomentTopology`
supplies the fills of the components of `Σ₀` (`compFill`), the maximal fills, the properties (a) and
(c), and the clean shell. This file assembles them into the exact shape used by
`sparse_comparison`:

* the shell `V = {|x - x_U|_∞ < R_*}` with `R_* ± w/2 ⊆ [1.55R, 1.90R]`, `w ≥ .33R/(1+m)`, missing
  the cubes `1.5q`;
* the maximal fills `H_j` contained in `V`, compact and pairwise disjoint, with `∂H_j` connected,
  `∂H_j ⊆ ⋃_{q ∈ Q_j} 1.5q`, `Q_j ⊆ M` pairwise disjoint, and `∂H_j` at sup-distance `≥ r/4` from
  every marked cell;
* "a point of `Z` lies only in unmarked cells": a marked cell meeting `V` lies in `⋃ H_j`;
* each `H_j` is the fill of a component of `Σ₀` (so lies in any set containing all such fills).
-/

public section

open Set Metric PDE IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A closed cell of side `r` lies in the concentric sup-ball of radius `r/2`. -/
theorem momGlue_momCell_subset_closedBall {r : ℝ} (hr : 0 < r) (q : Fin d → ℤ) :
    momCell r q ⊆ closedBall (r • latticePoint q) (r / 2) := by
  intro y hy
  rw [momCell_eq_pi hr] at hy
  rw [mem_closedBall, dist_pi_le_iff (by positivity)]
  intro i
  have hi := hy i (mem_univ i)
  change |y i - r * (q i : ℝ)| ≤ r / 2
  rw [abs_le]
  constructor <;> nlinarith only [hi.1, hi.2]

/-- **The topology of Step 4 for the marked set `M`** (Section 14). -/
theorem momGlue_topology (hd : 2 ≤ d) {r R : ℝ} (hr : 0 < r) (M : Finset (Fin d → ℤ))
    (hm : 100 * (M.card : ℝ) * r ≤ R) (hR : 1000 * r ≤ R) (xU : Vec d) :
    ∃ (Rs w : ℝ) (k : ℕ) (H : Fin k → Set (Vec d)) (Q : Fin k → Finset (Fin d → ℤ)),
      33 / 100 * R / (1 + (M.card : ℝ)) ≤ w ∧ 155 / 100 * R ≤ Rs - w / 2 ∧
      Rs + w / 2 ≤ 19 / 10 * R ∧
      (∀ j, IsCompact (H j)) ∧ (∀ j, H j ⊆ ball xU Rs) ∧
      (Pairwise fun i j => Disjoint (H i) (H j)) ∧
      (∀ j, IsPreconnected (frontier (H j))) ∧
      (∀ j, frontier (H j) ⊆ ⋃ q ∈ Q j, closedBall (r • latticePoint q) (3 * r / 4)) ∧
      (Pairwise fun i j => Disjoint (Q i) (Q j)) ∧ (∀ j, Q j ⊆ M) ∧
      (∀ j, ∀ x ∈ frontier (H j), ∀ q ∈ M, ∀ y ∈ momCell r q, r / 4 ≤ ‖x - y‖) ∧
      (∀ q ∈ M, momCell r q ∩ ball xU Rs ⊆ ⋃ j, H j) ∧
      (∀ q ∈ M, ∀ y ∈ closedBall (r • latticePoint q) (3 * r / 4), w / 2 ≤ |‖y - xU‖ - Rs|) ∧
      (∀ j, ∃ i ∈ M, H j = compFill (fun q : Fin d → ℤ => r • latticePoint q) (3 * r / 4) M
        (r • latticePoint i)) := by
  classical
  set c : (Fin d → ℤ) → Vec d := fun q => r • latticePoint q with hc
  set ρ : ℝ := 3 * r / 4 with hρdef
  have hρ : 0 ≤ ρ := by positivity
  have hρr : 2 * ρ ≤ 3 / 2 * r := by rw [hρdef]; linarith only
  obtain ⟨Rs, w, hw1, -, hRs1, hRs2, hshell, -, -, -, hmeet⟩ :=
    exists_clean_shell hd hρ hρr hr hm hR xU
  obtain ⟨𝓜, -, hmax, hdisj, hcover⟩ := exists_maximal_fills (c := c) (s := M) hd hρ
  set 𝓜' : Finset (Set (Vec d)) := 𝓜.filter (· ⊆ ball xU Rs) with h𝓜'
  let e : 𝓜' ≃ Fin 𝓜'.card := 𝓜'.equivFin
  have hcen : ∀ i ∈ M, c i ∈ cubeUnion c ρ M := fun i hi =>
    closedBall_subset_cubeUnion hi (mem_closedBall_self hρ)
  have hmem𝓜' : ∀ j : Fin 𝓜'.card, ((e.symm j : 𝓜') : Set (Vec d)) ∈ 𝓜 ∧
      ((e.symm j : 𝓜') : Set (Vec d)) ⊆ ball xU Rs := fun j =>
    Finset.mem_filter.mp (e.symm j).2
  have hex : ∀ j : Fin 𝓜'.card, ∃ i ∈ M, ((e.symm j : 𝓜') : Set (Vec d)) = compFill c ρ M (c i) :=
    fun j => hmax _ (hmem𝓜' j).1
  refine ⟨Rs, w, 𝓜'.card, fun j => ((e.symm j : 𝓜') : Set (Vec d)),
    fun j => M.filter (fun q => compFill c ρ M (c q) ⊆ ((e.symm j : 𝓜') : Set (Vec d))),
    hw1, by linarith only [hRs1], by linarith only [hRs2], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro j
    obtain ⟨i, hi, hj⟩ := hex j
    show IsCompact ((e.symm j : 𝓜') : Set (Vec d))
    rw [hj]
    exact compFill_isCompact hd _
  · exact fun j => (hmem𝓜' j).2
  · intro i j hij
    have hne : (e.symm i : 𝓜') ≠ e.symm j := fun h => hij (e.symm.injective h)
    exact hdisj _ (hmem𝓜' i).1 _ (hmem𝓜' j).1 (fun h => hne (Subtype.ext h))
  · intro j
    obtain ⟨i, hi, hj⟩ := hex j
    show IsPreconnected (frontier ((e.symm j : 𝓜') : Set (Vec d)))
    rw [hj]
    exact isPreconnected_frontier_compFill hd (hcen i hi)
  · intro j z hz
    obtain ⟨i, hi, hj⟩ := hex j
    have hz : z ∈ frontier (compFill c ρ M (c i)) := by rw [← hj]; exact hz
    have hzc := frontier_compFill_subset (c := c) (ρ := ρ) (s := M) (c i) hz
    have hzS := connectedComponentIn_subset _ _ hzc
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp hzS
    have hsub : closedBall (c q) ρ ⊆ connectedComponentIn (cubeUnion c ρ M) (c i) := by
      have h1 := (isPreconnected_closedBall (x := c q) (r := ρ)).subset_connectedComponentIn
        (x := z) hzq (closedBall_subset_cubeUnion hq)
      rw [connectedComponentIn_eq hzc]
      exact h1
    have hcq : c q ∈ connectedComponentIn (cubeUnion c ρ M) (c i) :=
      hsub (mem_closedBall_self hρ)
    have heq : compFill c ρ M (c q) = compFill c ρ M (c i) := by
      simp only [compFill]
      rw [connectedComponentIn_eq hcq]
    refine mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩, hzq⟩
    rw [heq, hj]
  · intro i j hij
    rw [Finset.disjoint_left]
    intro q hqi hqj
    have hqi' := Finset.mem_filter.mp hqi
    have hqj' := Finset.mem_filter.mp hqj
    have hne : (e.symm i : 𝓜') ≠ e.symm j := fun h => hij (e.symm.injective h)
    have hd0 : Disjoint ((e.symm i : 𝓜') : Set (Vec d)) ((e.symm j : 𝓜') : Set (Vec d)) :=
      hdisj _ (hmem𝓜' i).1 _ (hmem𝓜' j).1 (fun h => hne (Subtype.ext h))
    have hx : c q ∈ compFill c ρ M (c q) := subset_fill _ (mem_connectedComponentIn (hcen q hqi'.1))
    exact (Set.disjoint_left.mp hd0) (hqi'.2 hx) (hqj'.2 hx)
  · exact fun j q hq => (Finset.mem_filter.mp hq).1
  · intro j x hx q hq y hy
    obtain ⟨i, hi, hj⟩ := hex j
    have hx : x ∈ frontier (compFill c ρ M (c i)) := by rw [← hj]; exact hx
    have h1 := frontier_compFill_far (c := c) (ρ := ρ) (s := M) hq (c i) (ρ' := r / 2) hx
      (momGlue_momCell_subset_closedBall hr q hy)
    rw [dist_eq_norm] at h1
    have : ρ - r / 2 = r / 4 := by rw [hρdef]; ring
    linarith only [h1, this]
  · intro q hq y ⟨hyq, hyV⟩
    have hyb : y ∈ closedBall (c q) ρ :=
      closedBall_subset_closedBall (by rw [hρdef]; linarith only [hr])
        (momGlue_momCell_subset_closedBall hr q hyq)
    have hyS : y ∈ connectedComponentIn (cubeUnion c ρ M) (c q) :=
      (isPreconnected_closedBall (x := c q) (r := ρ)).subset_connectedComponentIn
        (mem_closedBall_self hρ) (closedBall_subset_cubeUnion hq) hyb
    obtain ⟨M₁, hM₁, hsub⟩ := hcover (c q) (hcen q hq)
    have hyM₁ : y ∈ M₁ := hsub (subset_fill _ hyS)
    obtain ⟨i, hi, hM₁i⟩ := hmax M₁ hM₁
    have hbig : M₁ ⊆ ball xU Rs := by
      rw [hM₁i]
      refine hmeet (c i) (hcen i hi) ⟨y, ?_, hyV⟩
      rw [← hM₁i]; exact hyM₁
    have hM₁' : M₁ ∈ 𝓜' := Finset.mem_filter.mpr ⟨hM₁, hbig⟩
    refine mem_iUnion.mpr ⟨e ⟨M₁, hM₁'⟩, ?_⟩
    simpa using hyM₁
  · intro q hq y hy
    by_contra hlt
    push Not at hlt
    have hyS : y ∈ cubeUnion c ρ M := closedBall_subset_cubeUnion hq hy
    have := Set.disjoint_left.mp hshell (show y ∈ {x : Fin d → ℝ | |dist x xU - Rs| < w / 2} from by
      simpa [dist_eq_norm] using hlt) hyS
    exact this
  · exact fun j => hex j

end IsotropicDrift.Construction

end
