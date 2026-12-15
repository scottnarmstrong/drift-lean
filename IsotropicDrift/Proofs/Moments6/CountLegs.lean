/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.Shift
public import IsotropicDrift.Proofs.Moments6.Targets
public import IsotropicDrift.Foundations.MomentComb.WalkCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The number of cells on a leg (Section 14, Step 5, visit count)

"By (b) and coordinate monotonicity, a leg of cells of `F` has at most `3d m(U)` cells. A dense cube
has at most `2 + 6dL_U ≤ 700 d^{3/2} m(U)` cells on its two legs."

* `walk_prefix_add_le`: if the first `n` steps of a walk stay in sets `J k` of coordinate values
  with `|J k| ≤ m`, then `n + d ≤ d m` (each step creates a new coordinate value, by
  monotonicity: `walk_steps_eq_sum_projected_card`);
* `leg_len_le_dense`: a leg of a dense cube has at most `3 d L_U` cells;
* `leg_len_le_sparse`: a leg of a sparse cube starting in `F` has at most `3 d m(U)` cells.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Foundations.MomentComb

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

theorem walk_prefix_add_le (a y : Fin d → ℤ) {n : ℕ} (hn : n ≤ walkLen a y)
    (J : Fin d → Finset ℤ) (hJ : ∀ j ≤ n, ∀ k, walkCell a y j k ∈ J k) {m : ℕ}
    (hm : ∀ k, (J k).card ≤ m) : n + d ≤ d * m := by
  have h := walk_steps_eq_sum_projected_card (n := n) (walkCell a y)
    (fun k => walkCell_monotone_or_antitone a y n k)
    (fun j hj => walkCell_step a y (lt_of_lt_of_le hj hn))
  rw [h]
  calc ∑ k, ((range (n + 1)).image fun j => walkCell a y j k).card ≤ ∑ k : Fin d, m := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (Finset.card_le_card ?_).trans (hm k)
        intro z hz
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        exact hJ j (by have := Finset.mem_range.mp hj; omega) k
    _ = d * m := by simp

theorem walkLen_add_le_of_box (a y : Fin d → ℤ) {B : ℕ} (hB : ∀ k, (y k - a k).natAbs + 1 ≤ B) :
    walkLen a y + d ≤ d * B := by
  refine walk_prefix_add_le a y le_rfl (fun k => Finset.Icc (min (a k) (y k)) (max (a k) (y k)))
    (fun j _ k => Finset.mem_Icc.mpr (walkCell_mem_Icc a y j k)) (m := B) fun k => ?_
  rw [Int.card_Icc]
  have : max (a k) (y k) - min (a k) (y k) = ((y k - a k).natAbs : ℤ) := by
    rcases le_total (a k) (y k) with h | h
    · rw [max_eq_right h, min_eq_left h]; omega
    · rw [max_eq_left h, min_eq_right h]; omega
  have := hB k
  omega

/-- The two sides of a cube bound the distance of the start of a walk to the target. -/
theorem natAbs_sub_le {U : LCube d} {a y : Fin d → ℤ} (ha : CellIn (5 / 2) U a)
    (hy : CellIn 1 U y) (k : Fin d) : (y k - a k).natAbs + 1 ≤ 3 * U.n := by
  have h1 := ha k
  have h2 := hy k
  have hn : (1 : ℝ) ≤ U.n := by
    have := h2
    have h3 : (0 : ℝ) ≤ |(y k : ℝ) - U.c k| := abs_nonneg _
    linarith only [this, h3]
  have h4 : |((y k - a k : ℤ) : ℝ)| ≤ 7 / 4 * U.n - 1 := by
    have e : ((y k - a k : ℤ) : ℝ) = ((y k : ℝ) - U.c k) - ((a k : ℝ) - U.c k) := by push_cast; ring
    rw [e]
    calc |((y k : ℝ) - U.c k) - ((a k : ℝ) - U.c k)|
        ≤ |(y k : ℝ) - U.c k| + |(a k : ℝ) - U.c k| := abs_sub _ _
      _ ≤ 7 / 4 * U.n - 1 := by linarith only [h1, h2]
  have h5 : ((y k - a k).natAbs : ℝ) = |((y k - a k : ℤ) : ℝ)| := by
    rw [Nat.cast_natAbs]; push_cast; rfl
  have h6 : (((y k - a k).natAbs + 1 : ℕ) : ℝ) ≤ ((3 * U.n : ℕ) : ℝ) := by
    push_cast
    rw [h5]
    linarith only [h4, hn]
  exact_mod_cast h6

namespace Env

variable {E : Env d}

/-- A leg of a dense cube has at most `3 d L_U` cells. -/
theorem leg_len_le_dense (hd : 1 ≤ d) {U : LCube d} (hD : E.Dense U) (hn : 20 ≤ U.n) {p : Vec d}
    (hp : p ∈ E.fr.scaled (12 / 5) U) {y : Fin d → ℤ} (hy : y ∈ cellsIn 1 U) :
    (E.leg U p y).len ≤ 3 * d * U.n := by
  rw [leg_dense hD]
  have h := walkLen_add_le_of_box (E.cellOf U p) y (B := 3 * U.n) fun k =>
    natAbs_sub_le (cellOf_cellIn hn hp) (cells_cellIn hy) k
  simp only
  nlinarith only [h, hd]

/-- A leg of a sparse cube starting in `F` has at most `3 d m(U)` cells. -/
theorem leg_len_le_sparse (hd : 1 ≤ d) {U : LCube d} (hD : ¬E.Dense U) {p : Vec d}
    (hp : p ∉ E.goodSet U) {y : Fin d → ℤ} (hy : y ∈ E.targets U)
    (h0 : (E.leg U p y).cell 0 ∈ E.fCells U) : (E.leg U p y).len ≤ 3 * d * E.m U := by
  classical
  have hlen1 : 1 ≤ (E.leg U p y).len := by
    rw [leg_cell] at h0
    rw [leg_sparse_bad hD hp]
    exact (runLen_spec (E := E) (E.cellOf U p) y (not_mem_fCells_of_target hD hy) h0).1
  have hle := leg_len_le_walkLen hD hp hy h0
  choose J hJ1 hJ2 using fun k => exists_hull_indices E U k
  have h := walk_prefix_add_le (E.cellOf U p) y (n := (E.leg U p y).len - 1) (by omega) J
    (fun j hj k => by
      have hmem := leg_mem_fCells hD hp hy h0 (m := j) (by omega)
      rw [leg_cell] at hmem
      exact hJ1 k _ ((E.mem_fCells_iff.mp hmem).2))
    (m := 3 * E.m U) hJ2
  have e : d * (3 * E.m U) = 3 * d * E.m U := by ring
  omega

end Env

end IsotropicDrift.Proofs.Moments6

end
