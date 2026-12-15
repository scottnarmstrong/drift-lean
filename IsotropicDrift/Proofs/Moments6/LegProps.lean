/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.Legs
import Mathlib.Tactic.Linarith

/-! # Properties of the legs (Section 14)

For a cube `U` with `n ≥ 20`, a start point `p ∈ 2.4 U` and a target `y` (a cell of `U`):

* `leg_cellIn`, `legEnd_cellIn`: the cells of the leg and the end cell `e` lie in `2.5 U`;
* for a sparse cube and `y ∉ F`: `runLen_spec` (the walk stays in `F` before `runLen`, leaves it
  at `runLen ≤ walkLen`), `legEnd_not_mem_fCells`, and the shape of the leg: empty if `p ∈ G_U`,
  otherwise either `u₀ ∈ F` and all its cells are in `F`, or the single cell `u₀ ∉ F`.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

namespace Env

variable {E : Env d}

theorem cellOf_cellIn {U : LCube d} (hn : 20 ≤ U.n) {p : Vec d}
    (hp : p ∈ E.fr.scaled (12 / 5) U) : CellIn (5 / 2) U (E.cellOf U p) :=
  IsotropicDrift.Proofs.Moments6.cellOf_cellIn E.fr hn hp

theorem leg_cellIn {U : LCube d} (hn : 20 ≤ U.n) {p : Vec d}
    (hp : p ∈ E.fr.scaled (12 / 5) U) {y : Fin d → ℤ} (hy : y ∈ cellsIn 1 U) (m : ℕ) :
    CellIn (5 / 2) U ((E.leg U p y).cell m) := by
  rw [leg_cell]
  exact cellIn_walkCell (cellOf_cellIn hn hp) (cellIn_mono (by norm_num) (cells_cellIn hy)) m

theorem legEnd_cellIn {U : LCube d} (hn : 20 ≤ U.n) {p : Vec d}
    (hp : p ∈ E.fr.scaled (12 / 5) U) {y : Fin d → ℤ} (hy : y ∈ cellsIn 1 U) :
    CellIn (5 / 2) U (E.legEnd U p y) := by
  by_cases hD : E.Dense U
  · rw [legEnd_dense hD]
    exact cellIn_mono (by norm_num) (cells_cellIn hy)
  · rw [legEnd_sparse hD]
    split_ifs
    · exact cellIn_walkCell (cellOf_cellIn hn hp) (cellIn_mono (by norm_num) (cells_cellIn hy)) _
    · exact cellIn_walkCell (cellOf_cellIn hn hp) (cellIn_mono (by norm_num) (cells_cellIn hy)) _

/-- A target of a sparse cube is not in `F`. -/
theorem not_mem_fCells_of_target {U : LCube d} (hD : ¬E.Dense U) {y : Fin d → ℤ}
    (hy : y ∈ E.targets U) : y ∉ E.fCells U := by
  rw [mem_targets_of_not_dense E hD] at hy
  rw [mem_fCells_iff]
  rintro ⟨-, hne⟩
  exact (Set.not_nonempty_iff_eq_empty.mpr (Set.disjoint_iff_inter_eq_empty.mp hy.2)) hne

/-- The run in `F`: the walk stays in `F` strictly before `runLen` and leaves `F` at `runLen`,
which is at most the length of the walk. -/
theorem runLen_spec {U : LCube d} (a y : Fin d → ℤ) (hy : y ∉ E.fCells U)
    (h0 : walkCell a y 0 ∈ E.fCells U) :
    1 ≤ E.runLen U (walkCell a y) ∧ walkCell a y (E.runLen U (walkCell a y)) ∉ E.fCells U ∧
      (∀ m, m < E.runLen U (walkCell a y) → walkCell a y m ∈ E.fCells U) ∧
      E.runLen U (walkCell a y) ≤ walkLen a y := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ walkCell a y m ∉ E.fCells U :=
    ⟨max 1 (walkLen a y), le_max_left _ _, by
      rw [walkCell_end a y (le_max_right _ _)]; exact hy⟩
  have hrun : E.runLen U (walkCell a y) = Nat.find hex := by
    unfold runLen
    rw [ite_eq_left h0, dite_eq_left hex]
    congr
  rw [hrun]
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1, hspec.2, fun m hm => ?_, ?_⟩
  · by_cases hm0 : m = 0
    · subst hm0; exact h0
    · have := Nat.find_min hex hm
      rw [not_and_or, not_not] at this
      rcases this with h1 | h1
      · exact absurd (Nat.pos_of_ne_zero hm0) h1
      · exact h1
  · have hle : Nat.find hex ≤ max 1 (walkLen a y) := Nat.find_min' hex ⟨le_max_left _ _, by
      rw [walkCell_end a y (le_max_right _ _)]; exact hy⟩
    rcases le_or_gt 1 (walkLen a y) with h1 | h1
    · rwa [max_eq_right h1] at hle
    · have : walkLen a y = 0 := by omega
      exfalso
      have := walkCell_end a y (m := 0) (by omega)
      rw [this] at h0
      exact hy h0

/-- The end cell of a sparse cube lies outside `F`. -/
theorem legEnd_not_mem_fCells {U : LCube d} (hD : ¬E.Dense U) (p : Vec d) {y : Fin d → ℤ}
    (hy : y ∈ E.targets U) : E.legEnd U p y ∉ E.fCells U := by
  have hyF := not_mem_fCells_of_target hD hy
  rw [legEnd_sparse hD]
  split_ifs with h0
  · exact (runLen_spec (E := E) (E.cellOf U p) y hyF h0).2.1
  · exact h0

/-- A nonempty leg of a sparse cube starting in `F` consists of cells of `F`. -/
theorem leg_mem_fCells {U : LCube d} (hD : ¬E.Dense U) {p : Vec d} (hp : p ∉ E.goodSet U)
    {y : Fin d → ℤ} (hy : y ∈ E.targets U) (h0 : (E.leg U p y).cell 0 ∈ E.fCells U) {m : ℕ}
    (hm : m < (E.leg U p y).len) : (E.leg U p y).cell m ∈ E.fCells U := by
  rw [leg_cell] at h0 ⊢
  rw [leg_sparse_bad hD hp] at hm
  exact (runLen_spec (E := E) (E.cellOf U p) y (not_mem_fCells_of_target hD hy) h0).2.2.1 m hm

/-- A leg of a sparse cube starting outside `F` is a single cell. -/
theorem leg_len_of_not_mem {U : LCube d} (hD : ¬E.Dense U) {p : Vec d} (hp : p ∉ E.goodSet U)
    {y : Fin d → ℤ} (h0 : (E.leg U p y).cell 0 ∉ E.fCells U) : (E.leg U p y).len = 1 := by
  classical
  rw [leg_cell] at h0
  rw [leg_sparse_bad hD hp]
  unfold runLen
  rw [ite_eq_right h0]

/-- The length of a leg of a sparse cube starting in `F` is at most the walk length. -/
theorem leg_len_le_walkLen {U : LCube d} (hD : ¬E.Dense U) {p : Vec d} (hp : p ∉ E.goodSet U)
    {y : Fin d → ℤ} (hy : y ∈ E.targets U) (h0 : (E.leg U p y).cell 0 ∈ E.fCells U) :
    (E.leg U p y).len ≤ walkLen (E.cellOf U p) y := by
  rw [leg_cell] at h0
  rw [leg_sparse_bad hD hp]
  exact (runLen_spec (E := E) (E.cellOf U p) y (not_mem_fCells_of_target hD hy) h0).2.2.2

end Env

end IsotropicDrift.Proofs.Moments6

end
