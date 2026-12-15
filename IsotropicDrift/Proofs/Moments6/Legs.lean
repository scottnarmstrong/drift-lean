/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.Data
public import IsotropicDrift.Proofs.Moments6.Walk
import Mathlib.Tactic.Linarith

/-! # Legs of a cube (Section 14, Step 5)

"For a target `y` and `p ∈ {p₋, p₊}`, the *leg* of `p` is the walk from `p` to `y` if `U` is
dense. If `U` is sparse, let `F` be the set of cells in `2.6U` that meet `H_U`: the leg is empty
if `p ∈ G_U`, and otherwise consists of the first cell `u₀ ∋ p` of the walk and the following
cells `u₁, …, u_k` as long as they lie in `F`; `e` denotes the next cell of the walk, or
`e := u₀` (and `k = 0`) if `u₀ ∉ F`. The target minimizes `∑_u ψ_U(u)` over the cells of the two
legs, counted with multiplicity."

A leg is a list `cell 0, …, cell (len - 1)` of cells of the lattice of `U` (`Leg`).

* `leg U p y`, `legEnd U p y`: the leg of `p` to the target `y` and its end cell `e`
  (`e = y` if `U` is dense);
* `legCost`, `target`: the cost `∑ ψ` over the two legs and the target minimizing it among
  `targets U`;
* `cellIn_walkCell`, `leg_cellIn`, `legEnd_cellIn`: the legs and `e` stay in `2.5 U`;
* `legEnd_not_mem_fCells`, `leg_mem_fCells`: the leg of a sparse cube consists of cells of `F`
  (unless it is the single cell `u₀ ∉ F`) and `e ∉ F`.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

/-- A leg: the cells `cell 0, …, cell (len - 1)`. -/
structure Leg (d : ℕ) where
  /-- the number of cells -/
  len : ℕ
  /-- the `m`-th cell -/
  cell : ℕ → (Fin d → ℤ)

section walkbox

/-- Coordinatewise intervals are preserved by the walk. -/
theorem cellIn_walkCell {t : ℝ} {U : LCube d} {a y : Fin d → ℤ} (ha : CellIn t U a)
    (hy : CellIn t U y) (m : ℕ) : CellIn t U (walkCell a y m) := by
  intro k
  obtain ⟨h1, h2⟩ := walkCell_mem_Icc a y m k
  have h1' : ((min (a k) (y k) : ℤ) : ℝ) ≤ walkCell a y m k := by exact_mod_cast h1
  have h2' : (walkCell a y m k : ℝ) ≤ ((max (a k) (y k) : ℤ) : ℝ) := by exact_mod_cast h2
  have hak := ha k
  have hyk := hy k
  rcases le_total (a k) (y k) with h | h
  · rw [min_eq_left h] at h1'
    rw [max_eq_right h] at h2'
    have hn := abs_le.mp (show |(y k : ℝ) - U.c k| ≤ (t * U.n - 1) / 2 by linarith only [hyk])
    have hn' := abs_le.mp (show |(a k : ℝ) - U.c k| ≤ (t * U.n - 1) / 2 by linarith only [hak])
    have : |(walkCell a y m k : ℝ) - U.c k| ≤ (t * U.n - 1) / 2 := by
      rw [abs_le]; constructor <;> linarith only [h1', h2', hn.1, hn.2, hn'.1, hn'.2]
    linarith only [this]
  · rw [min_eq_right h] at h1'
    rw [max_eq_left h] at h2'
    have hn := abs_le.mp (show |(y k : ℝ) - U.c k| ≤ (t * U.n - 1) / 2 by linarith only [hyk])
    have hn' := abs_le.mp (show |(a k : ℝ) - U.c k| ≤ (t * U.n - 1) / 2 by linarith only [hak])
    have : |(walkCell a y m k : ℝ) - U.c k| ≤ (t * U.n - 1) / 2 := by
      rw [abs_le]; constructor <;> linarith only [h1', h2', hn.1, hn.2, hn'.1, hn'.2]
    linarith only [this]

theorem cellIn_mono {t t' : ℝ} (h : t ≤ t') {U : LCube d} {j : Fin d → ℤ} (hj : CellIn t U j) :
    CellIn t' U j := by
  intro k
  have := hj k
  have hn : (0 : ℝ) ≤ U.n := Nat.cast_nonneg _
  nlinarith only [this, h, hn]

end walkbox

namespace Env

variable (E : Env d)

/-- The index of the cell of the lattice of `U` assigned to the point `p`. -/
@[expose] noncomputable def cellOf (U : LCube d) (p : Vec d) : Fin d → ℤ :=
  momCellIndex (E.fr.u U.lev) p

/-- The number of cells of the leg of a sparse cube that starts in `F`: the walk `w` runs through
`F` up to the first index `n ≥ 1` with `w n ∉ F`. -/
@[expose] noncomputable def runLen (U : LCube d) (w : ℕ → Fin d → ℤ) : ℕ :=
  haveI := Classical.propDecidable
  if w 0 ∈ E.fCells U then
    (if h : ∃ m, 1 ≤ m ∧ w m ∉ E.fCells U then Nat.find h else 1)
  else 1

/-- The leg of `p` to the target `y`: the walk from the cell of `p` to `y` if `U` is dense; if `U`
is sparse, empty if `p ∈ G_U`, and otherwise the first cell and the following cells in `F`. -/
@[expose] noncomputable def leg (U : LCube d) (p : Vec d) (y : Fin d → ℤ) : Leg d :=
  haveI := Classical.propDecidable
  if E.Dense U then ⟨walkLen (E.cellOf U p) y + 1, walkCell (E.cellOf U p) y⟩
  else if p ∈ E.goodSet U then ⟨0, walkCell (E.cellOf U p) y⟩
  else ⟨E.runLen U (walkCell (E.cellOf U p) y), walkCell (E.cellOf U p) y⟩

/-- The cell `e` where the leg stops: `y` for a dense cube; for a sparse cube the next cell of the
walk, or `u₀` if `u₀ ∉ F`. -/
@[expose] noncomputable def legEnd (U : LCube d) (p : Vec d) (y : Fin d → ℤ) : Fin d → ℤ :=
  haveI := Classical.propDecidable
  if E.Dense U then y
  else if walkCell (E.cellOf U p) y 0 ∈ E.fCells U then
    walkCell (E.cellOf U p) y (E.runLen U (walkCell (E.cellOf U p) y))
  else walkCell (E.cellOf U p) y 0

/-- The cost `∑ ψ` over the cells of the two legs of the points `pp 0, pp 1` to `y`, counted with
multiplicity. -/
@[expose] noncomputable def legCost (U : LCube d) (pp : Fin 2 → Vec d) (y : Fin d → ℤ) : ℝ :=
  ∑ i : Fin 2, ∑ m ∈ range (E.leg U (pp i) y).len, E.ψ (U.lev - 1) ((E.leg U (pp i) y).cell m)

/-- The target: a cell of `targets U` minimizing the cost of the two legs. -/
@[expose] noncomputable def target (U : LCube d) (pp : Fin 2 → Vec d) : Fin d → ℤ :=
  haveI := Classical.propDecidable
  if h : (E.targets U).Nonempty then (exists_min_image _ (E.legCost U pp) h).choose
  else fun _ => 0

theorem target_spec {U : LCube d} (pp : Fin 2 → Vec d) (h : (E.targets U).Nonempty) :
    E.target U pp ∈ E.targets U ∧ ∀ y ∈ E.targets U, E.legCost U pp (E.target U pp) ≤ E.legCost U pp y := by
  classical
  unfold target
  rw [dite_eq_left h]
  exact (exists_min_image _ (E.legCost U pp) h).choose_spec

section lemmas

variable {E}

theorem cells_cellIn {U : LCube d} {j : Fin d → ℤ} (h : j ∈ cellsIn 1 U) : CellIn 1 U j :=
  (mem_cellsIn (by norm_num)).mp h

theorem leg_dense {U : LCube d} (hD : E.Dense U) (p : Vec d) (y : Fin d → ℤ) :
    E.leg U p y = ⟨walkLen (E.cellOf U p) y + 1, walkCell (E.cellOf U p) y⟩ := by
  classical
  unfold leg
  rw [ite_eq_left hD]

theorem leg_sparse_good {U : LCube d} (hD : ¬E.Dense U) {p : Vec d} (hp : p ∈ E.goodSet U)
    (y : Fin d → ℤ) : E.leg U p y = ⟨0, walkCell (E.cellOf U p) y⟩ := by
  classical
  unfold leg
  rw [ite_eq_right hD, ite_eq_left hp]

theorem leg_sparse_bad {U : LCube d} (hD : ¬E.Dense U) {p : Vec d} (hp : p ∉ E.goodSet U)
    (y : Fin d → ℤ) :
    E.leg U p y = ⟨E.runLen U (walkCell (E.cellOf U p) y), walkCell (E.cellOf U p) y⟩ := by
  classical
  unfold leg
  rw [ite_eq_right hD, ite_eq_right hp]

theorem legEnd_dense {U : LCube d} (hD : E.Dense U) (p : Vec d) (y : Fin d → ℤ) :
    E.legEnd U p y = y := by
  classical
  unfold legEnd
  rw [ite_eq_left hD]

theorem legEnd_sparse {U : LCube d} (hD : ¬E.Dense U) (p : Vec d) (y : Fin d → ℤ) :
    E.legEnd U p y =
      if walkCell (E.cellOf U p) y 0 ∈ E.fCells U then
        walkCell (E.cellOf U p) y (E.runLen U (walkCell (E.cellOf U p) y))
      else walkCell (E.cellOf U p) y 0 := by
  classical
  unfold legEnd
  rw [ite_eq_right hD]
  split_ifs <;> rfl

theorem leg_cell {U : LCube d} (p : Vec d) (y : Fin d → ℤ) :
    (E.leg U p y).cell = walkCell (E.cellOf U p) y := by
  classical
  unfold leg
  split_ifs <;> rfl

end lemmas

end Env

end IsotropicDrift.Proofs.Moments6

end
