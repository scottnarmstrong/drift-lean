/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments2.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The cells meeting a coordinate ball (Section 14)

The cells of side `r` meeting a set contained in `{x : ∀ i, |x i - x₀ i| < t}` are at most
`(2t/r + 2)^d` and cover the set. Ported from the module
(`Moments3/Norms.lean`, `momRatio_meeting_cells`), adapted from the Euclidean ball to the
coordinate ball.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The cells of side `r` meeting `Z ⊆ {x : ∀ i, |x i - x₀ i| < t}`: at most `(2t/r+2)^d`, and they
cover `Z`. -/
theorem sparse_cells_cover {r : ℝ} (hr : 0 < r) (x₀ : Vec d) {t : ℝ} (ht : 0 ≤ t) {Z : Set (Vec d)}
    (hZ : ∀ x ∈ Z, ∀ i, |x i - x₀ i| < t) :
    ∃ J : Finset (Fin d → ℤ), (∀ j ∈ J, (momCell r j ∩ Z).Nonempty) ∧
      Z ⊆ (⋃ j ∈ J, momCell r j) ∧ (J.card : ℝ) ≤ (2 * t / r + 2) ^ d := by
  classical
  let I (i : Fin d) : Finset ℤ :=
    Finset.Icc ⌈(x₀ i - t) / r - 1 / 2⌉ ⌊(x₀ i + t) / r + 1 / 2⌋
  refine ⟨(Fintype.piFinset I).filter fun j => (momCell r j ∩ Z).Nonempty,
    fun j hj => (Finset.mem_filter.mp hj).2, fun x hx => ?_, ?_⟩
  · have hmem := mom_mem_cell_index hr x
    refine mem_iUnion₂.mpr ⟨momCellIndex r x, Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i => ?_, ⟨x, hmem, hx⟩⟩, hmem⟩
    have hi := hZ x hx i
    rw [abs_lt] at hi
    rw [momCell_eq_pi hr] at hmem
    have hc := hmem i (mem_univ i)
    refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
    · have h : (x₀ i - t) / r ≤ (momCellIndex r x i : ℝ) + 1 / 2 := by
        rw [div_le_iff₀ hr, mul_comm]
        linarith only [hi.1, hc.2]
      linarith only [h]
    · have h : (momCellIndex r x i : ℝ) - 1 / 2 ≤ (x₀ i + t) / r := by
        rw [le_div_iff₀ hr, mul_comm]
        linarith only [hi.2, hc.1]
      linarith only [h]
  · have hI (i : Fin d) : ((I i).card : ℝ) ≤ 2 * t / r + 2 := by
      have h1 := Int.le_ceil ((x₀ i - t) / r - 1 / 2)
      have h2 := Int.floor_le ((x₀ i + t) / r + 1 / 2)
      have e : (x₀ i + t) / r - (x₀ i - t) / r = 2 * t / r := by ring
      have hnn : (0 : ℝ) ≤ 2 * t / r + 2 := by positivity
      rw [Int.card_Icc]
      rcases le_total (⌊(x₀ i + t) / r + 1 / 2⌋ + 1 - ⌈(x₀ i - t) / r - 1 / 2⌉) 0 with h | h
      · rw [Int.toNat_of_nonpos h, Nat.cast_zero]
        exact hnn
      · have hc : (((⌊(x₀ i + t) / r + 1 / 2⌋ + 1 -
              ⌈(x₀ i - t) / r - 1 / 2⌉).toNat : ℕ) : ℝ) =
            ((⌊(x₀ i + t) / r + 1 / 2⌋ + 1 - ⌈(x₀ i - t) / r - 1 / 2⌉ : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg h
        rw [hc]
        push_cast
        linarith only [h1, h2, e]
    refine (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ?_
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => hI i).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end IsotropicDrift.Construction

end
