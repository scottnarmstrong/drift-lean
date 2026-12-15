/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.Data
import IsotropicDrift.Foundations.GeomTopo.BoxProps
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! # Coordinate indices of the cells meeting `H_U` (Section 14, property (b))

"(b) `π_k(Σ̂) = π_k(Σ)` for every coordinate projection `π_k`. Hence the cells of level `h` meeting
`H_U` take at most `3m` values of each coordinate index."

With box hulls the same count holds: a group of `g` marked cubes `1.5q` has
a bounding box with sides at most `1.5 r g`, and the cells of side `r` meeting an interval of length
`ℓ` take at most `⌊ℓ/r⌋ + 2` index values in a coordinate; with `ℓ ≤ 1.5 r g` and `g ≥ 1` this is
at most `3g`, so the total is at most `3m` (`exists_hull_indices`).
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

/-- The integers in a closed real interval `[A, B]` are at most `⌊B - A⌋ + 1`. -/
private theorem card_Icc_ceil_floor_le (A B : ℝ) :
    ((Finset.Icc ⌈A⌉ ⌊B⌋).card : ℤ) ≤ max (⌊B - A⌋ + 1) 0 := by
  rw [Int.card_Icc]
  have h1 := Int.le_ceil A
  have h2 := Int.floor_le B
  have h3 : ⌊B⌋ - ⌈A⌉ ≤ ⌊B - A⌋ := by
    refine Int.le_floor.mpr ?_
    push_cast
    linarith only [h1, h2]
  omega

/-- A group of `g ≥ 1` cubes: at most `3 g` indices in a coordinate. -/
private theorem card_indices_group_le {u α β : ℝ} (hu : 0 < u) {g : ℕ} (hg : 1 ≤ g)
    (hside : β - α ≤ 3 * u / 2 * g) :
    (Finset.Icc ⌈α / u - 1 / 2⌉ ⌊β / u + 1 / 2⌋).card ≤ 3 * g := by
  have h := card_Icc_ceil_floor_le (α / u - 1 / 2) (β / u + 1 / 2)
  have hBA : (β / u + 1 / 2) - (α / u - 1 / 2) ≤ 3 / 2 * g + 1 := by
    have : (β - α) / u ≤ 3 / 2 * g := by
      rw [div_le_iff₀ hu]; linarith only [hside]
    have e : (β / u + 1 / 2) - (α / u - 1 / 2) = (β - α) / u + 1 := by
      rw [sub_div]; ring
    linarith only [this, e]
  have hq : 2 * ⌊(β / u + 1 / 2) - (α / u - 1 / 2)⌋ ≤ 3 * (g : ℤ) + 2 := by
    have h1 := Int.floor_le ((β / u + 1 / 2) - (α / u - 1 / 2))
    have h2 : (2 * ⌊(β / u + 1 / 2) - (α / u - 1 / 2)⌋ : ℝ) ≤ 3 * g + 2 := by linarith only [h1, hBA]
    exact_mod_cast h2
  omega

/-- **Property (b).** The `k`-th grid index of a cell meeting `H_U` takes at most `3 m(U)` values. -/
theorem exists_hull_indices (E : Env d) (U : LCube d) (k : Fin d) :
    ∃ J : Finset ℤ, (∀ j : Fin d → ℤ,
      (momCell (E.fr.u U.lev) j ∩ E.hullSet U).Nonempty → j k ∈ J) ∧ J.card ≤ 3 * E.m U := by
  classical
  have hu := E.fr.u_pos U.lev
  have hbox := E.isBoxHulls_groups U
  set u := E.fr.u U.lev with hudef
  let J : Finset (Fin d → ℤ) → Finset ℤ := fun G =>
    Finset.Icc ⌈boxLo u (E.center U) G k / u - 1 / 2⌉ ⌊boxHi u (E.center U) G k / u + 1 / 2⌋
  refine ⟨(E.groups U).biUnion J, ?_, ?_⟩
  · intro j ⟨x, hxj, hxH⟩
    obtain ⟨G, hG, hxG⟩ := Set.mem_iUnion₂.mp hxH
    refine Finset.mem_biUnion.mpr ⟨G, hG, ?_⟩
    rw [momCell_eq_pi hu] at hxj
    have hk := hxj k (Set.mem_univ k)
    have hα := hxG.1 k
    have hβ := hxG.2 k
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.ceil_le]
      have : boxLo u (E.center U) G k ≤ u * ((j k : ℝ) + 1 / 2) := by linarith only [hα, hk.2]
      rw [sub_le_iff_le_add, div_le_iff₀ hu]
      linarith only [this]
    · rw [Int.le_floor]
      have : u * ((j k : ℝ) - 1 / 2) ≤ boxHi u (E.center U) G k := by linarith only [hβ, hk.1]
      have h2 : (j k : ℝ) - 1 / 2 ≤ boxHi u (E.center U) G k / u := by
        rw [le_div_iff₀ hu]; linarith only [this]
      linarith only [h2]
  · calc ((E.groups U).biUnion J).card ≤ ∑ G ∈ E.groups U, (J G).card := Finset.card_biUnion_le
      _ ≤ ∑ G ∈ E.groups U, 3 * G.card := by
        refine Finset.sum_le_sum fun G hG => ?_
        exact card_indices_group_le hu (Finset.card_pos.mpr (hbox.nonempty G hG)) (hbox.side_le G hG k)
      _ = 3 * ∑ G ∈ E.groups U, G.card := by rw [Finset.mul_sum]
      _ ≤ 3 * E.m U := Nat.mul_le_mul_left _ hbox.sum_card_le

end IsotropicDrift.Proofs.Moments6

end
