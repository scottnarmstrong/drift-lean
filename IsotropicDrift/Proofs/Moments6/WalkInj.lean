/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.LegProps
import Mathlib.Tactic.Linarith

/-! # The cells of a leg are distinct (Section 14, Step 5)

"Legs are parts of walks" and "the cells of a leg are distinct by coordinate monotonicity": the walk
cells `walkCell a y m`, `m ≤ walkLen a y`, are pairwise distinct (`walkCell_injOn`), since the
`ℓ¹`-distance of `walkCell a y m` from `a` is `m`; hence the legs `leg_len_le_succ` (at most
`walkLen + 1` cells) have pairwise distinct cells (`leg_cell_injOn`), and sums over the set of cells
of a leg are the sums with multiplicity.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

theorem walkCell_injOn (a y : Fin d → ℤ) : Set.InjOn (walkCell a y) (Set.Iic (walkLen a y)) := by
  intro m hm m' hm' h
  have hcnt : ∀ k, walkCnt a y m k = walkCnt a y m' k := by
    intro k
    have hk := congrFun h k
    simp only [walkCell] at hk
    by_cases hz : wLen a y k = 0
    · have h1 := walkCnt_le a y m k
      have h2 := walkCnt_le a y m' k
      omega
    · have hne : y k - a k ≠ 0 := by
        intro h0; apply hz; simp [wLen, h0]
      have hs : Int.sign (y k - a k) ≠ 0 := by
        rw [Ne, Int.sign_eq_zero_iff_zero]; exact hne
      have := mul_left_cancel₀ hs (add_left_cancel hk)
      exact_mod_cast this
  have hs := sum_walkCnt a y m
  have hs' := sum_walkCnt a y m'
  simp only [hcnt] at hs
  have hm1 : m ≤ walkLen a y := hm
  have hm2 : m' ≤ walkLen a y := hm'
  rw [hs'] at hs
  rw [min_eq_left hm1, min_eq_left hm2] at hs
  exact hs.symm

namespace Env

variable {E : Env d}

theorem leg_len_le_succ {U : LCube d} (p : Vec d) {y : Fin d → ℤ}
    (hyt : ¬E.Dense U → y ∈ E.targets U) :
    (E.leg U p y).len ≤ walkLen (E.cellOf U p) y + 1 := by
  by_cases hD : E.Dense U
  · rw [leg_dense hD]
  · by_cases hp : p ∈ E.goodSet U
    · rw [leg_sparse_good hD hp]; exact Nat.zero_le _
    · by_cases h0 : (E.leg U p y).cell 0 ∈ E.fCells U
      · exact (leg_len_le_walkLen hD hp (hyt hD) h0).trans (Nat.le_succ _)
      · rw [leg_len_of_not_mem hD hp h0]; omega

theorem leg_cell_injOn {U : LCube d} (p : Vec d) {y : Fin d → ℤ}
    (hyt : ¬E.Dense U → y ∈ E.targets U) :
    Set.InjOn (E.leg U p y).cell ↑(Finset.range (E.leg U p y).len) := by
  have hl := leg_len_le_succ (E := E) p hyt
  rw [leg_cell]
  intro m hm m' hm' h
  refine walkCell_injOn (E.cellOf U p) y ?_ ?_ h
  · have := Finset.mem_range.mp hm; simp only [Set.mem_Iic]; omega
  · have := Finset.mem_range.mp hm'; simp only [Set.mem_Iic]; omega

end Env

end IsotropicDrift.Proofs.Moments6

end
