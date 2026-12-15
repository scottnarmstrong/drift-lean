/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomTopo.BoxProps
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval

/-! # Coordinate indices of the cells meeting the box hulls (Section 14)

"(b) … Hence the cells of level `h` meeting `H_U` take at most `3m` values of each coordinate
index." Cells have side `r`, with centres `c₀ + r j`, `j ∈ ℤ`, in each coordinate (the grid
`x_{Q'} + r ℤ^d`).

`exists_finset_indices_meeting_Icc`: the grid indices whose cell meets the coordinate interval
`[α, β]` form a set of at most `(β - α)/r + 2` integers.

`IsBoxHulls.exists_coordinate_indices`: for the box hulls (sides `≤ 1.5 r |G|`, coordinate
projections `π_k(boxHull G) = [lo_k, hi_k]`), at most `1.5 m + 2 |Γ| ≤ 3.5 m` values of the
`k`-th grid index. (The paper's `3m` for fills is `3` per cube; with boxes the constant is `3.5`,
which only changes `C_1 = 700 d^{3/2} 5^d` of Section 14 by a factor below 2.)
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations

/-- The grid indices whose cell meets `[α, β]` in the coordinate. -/
theorem exists_finset_indices_meeting_Icc {r : ℝ} (hr : 0 < r) (c₀ α β : ℝ) :
    ∃ J : Finset ℤ, (∀ j : ℤ, (∃ x ∈ Icc α β, |x - (c₀ + r * j)| ≤ r / 2) → j ∈ J) ∧
      (J.card : ℝ) ≤ max ((β - α) / r + 2) 0 := by
  have e1 : (α - c₀) / r - 1 / 2 = (α - c₀ - r / 2) / r := by field_simp
  have e2 : (β - c₀) / r + 1 / 2 = (β - c₀ + r / 2) / r := by field_simp
  refine ⟨Finset.Icc ⌈(α - c₀) / r - 1 / 2⌉ ⌊(β - c₀) / r + 1 / 2⌋, ?_, ?_⟩
  · rintro j ⟨x, ⟨hx1, hx2⟩, hx⟩
    rw [Finset.mem_Icc]
    have h := abs_le.mp hx
    constructor
    · rw [Int.ceil_le, e1, div_le_iff₀ hr]
      linarith [h.1, h.2]
    · rw [Int.le_floor, e2, le_div_iff₀ hr]
      linarith [h.1, h.2]
  · rw [Int.card_Icc]
    have h1 := Int.le_ceil ((α - c₀) / r - 1 / 2)
    have h2 := Int.floor_le ((β - c₀) / r + 1 / 2)
    have e3 : (β - α) / r = (β - c₀) / r - (α - c₀) / r := by
      rw [← sub_div]; congr 1; ring
    set n : ℤ := ⌊(β - c₀) / r + 1 / 2⌋ + 1 - ⌈(α - c₀) / r - 1 / 2⌉ with hn
    rcases le_or_gt 0 n with hn0 | hn0
    · have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
        have := Int.toNat_of_nonneg hn0
        exact_mod_cast this
      rw [hcast]
      refine le_trans ?_ (le_max_left _ _)
      rw [hn]
      push_cast
      linarith
    · rw [Int.toNat_of_nonpos hn0.le]
      simp
  
variable {ι : Type*} {d : ℕ} {r : ℝ} {c : ι → Vec d} {s : Finset ι} {Γ : Finset (Finset ι)}

/-- Property (b) of Section 14: the `k`-th grid index of the cells meeting the union of the boxes takes
at most `3.5 m` values, `m = |s|` the number of marked cubes. -/
theorem IsBoxHulls.exists_coordinate_indices (h : IsBoxHulls r c s Γ) (hr : 0 < r) (c₀ : ℝ)
    (k : Fin d) :
    ∃ J : Finset ℤ, (∀ j : ℤ, (∃ G ∈ Γ, ∃ x ∈ boxHull r c G, |x k - (c₀ + r * j)| ≤ r / 2) →
      j ∈ J) ∧ (J.card : ℝ) ≤ 7 / 2 * s.card := by
  classical
  choose! J hJ1 hJ2 using fun G (_ : G ∈ Γ) =>
    exists_finset_indices_meeting_Icc hr c₀ (boxLo r c G k) (boxHi r c G k)
  refine ⟨Γ.biUnion J, ?_, ?_⟩
  · rintro j ⟨G, hG, x, hx, hxj⟩
    exact Finset.mem_biUnion.mpr ⟨G, hG, hJ1 G hG j ⟨x k, ⟨hx.1 k, hx.2 k⟩, hxj⟩⟩
  · have hG : ∀ G ∈ Γ, ((J G).card : ℝ) ≤ 3 / 2 * G.card + 2 := by
      intro G hG
      refine (hJ2 G hG).trans ?_
      have hside := h.side_le G hG k
      have : (boxHi r c G k - boxLo r c G k) / r ≤ 3 / 2 * G.card := by
        rw [div_le_iff₀ hr]; linarith
      have hpos : (0 : ℝ) ≤ (boxHi r c G k - boxLo r c G k) / r + 2 := by
        have := boxHi_sub_boxLo_ge (r := r) (c := c) (h.nonempty G hG) k
        have : 0 ≤ (boxHi r c G k - boxLo r c G k) / r := div_nonneg (by linarith [hr]) hr.le
        linarith
      rw [max_eq_left hpos]
      linarith
    calc (((Γ.biUnion J).card : ℕ) : ℝ) ≤ ((∑ G ∈ Γ, (J G).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ G ∈ Γ, ((J G).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ G ∈ Γ, (3 / 2 * (G.card : ℝ) + 2) := Finset.sum_le_sum hG
      _ = 3 / 2 * ((∑ G ∈ Γ, G.card : ℕ) : ℝ) + 2 * Γ.card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          push_cast
          simp [mul_comm]
      _ ≤ 7 / 2 * s.card := by
          have h1 : ((∑ G ∈ Γ, G.card : ℕ) : ℝ) ≤ s.card := by exact_mod_cast h.sum_card_le
          have h2 : (Γ.card : ℝ) ≤ s.card := by exact_mod_cast h.card_le_card
          linarith

end IsotropicDrift.Foundations
