/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments2.Cells
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Cubes of the tree of comparisons (Section 14, Steps 4–5)

A *cube of level `i`*, `1 ≤ i ≤ I`, is a cell of level `i` (`i < I`) or `Q_top` (`i = I`); it has
center `x_U` and side `R_U = L_U r` with `r = r_{i-1}` and `10^4 √d ≤ L_U ≤ L_{i-1}`. A cube is
recorded by the integer data `(i, c, n)`: its center is `r_{i-1} c` and its side is `n r_{i-1}`
(the lattice unit of level `i` is `Frame.u i = r_{i-1}`, `r_{-1} := r_0`). A cell of level `h`
with index `j` (center `r_h j`) is the cube `cellCube h j`; its center index in the lattice of
level `h - 1` is `L_{h-1} j`.

* `Frame`: the scales `r_h` and the ratios `L_h = r_{h+1}/r_h` (odd integers `≥ 10^4 √d`);
* `LCube.scaled t U`: the closed concentric cube `t U`;
* `CellIn t U j`: the closed cell `j` (of the level below `U`) lies in `t U`; `cellsIn t U`;
* `momCell_subset_scaled`, `cellOf_cellIn`: the cell of a point of `2.4 U` lies in `2.5 U`.
-/

public section

open PDE Set Finset IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

/-- The scales `r_h` and the ratios `L_h = r_{h+1}/r_h` of Steps 3–5. -/
structure Frame (d : ℕ) where
  /-- the scale `r_h` -/
  r : ℕ → ℝ
  /-- the ratio `L_h = r_{h+1}/r_h` -/
  L : ℕ → ℕ
  r_pos : ∀ h, 0 < r h
  r_succ : ∀ h, r (h + 1) = L h * r h
  L_odd : ∀ h, Odd (L h)
  L_large : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (L h : ℝ)

/-- A cube of level `lev`: center `r_{lev-1} c`, side `n r_{lev-1}`. -/
@[ext] structure LCube (d : ℕ) where
  /-- the level `i` -/
  lev : ℕ
  /-- the center, in units of `r_{i-1}` -/
  c : Fin d → ℤ
  /-- the side `L_U`, in units of `r_{i-1}` -/
  n : ℕ

noncomputable instance : DecidableEq (LCube d) := Classical.decEq _

namespace Frame

variable (F : Frame d)

/-- The lattice unit of cubes of level `i`: `r_{i-1}` (and `r_0` for `i = 0`). -/
@[expose] def u (i : ℕ) : ℝ := F.r (i - 1)

theorem u_pos (i : ℕ) : 0 < F.u i := F.r_pos _

/-- The closed concentric cube `t U` (side `t R_U`). -/
@[expose] def scaled (t : ℝ) (U : LCube d) : Set (Vec d) :=
  {x | ∀ k, |x k - F.u U.lev * U.c k| ≤ t * (U.n * F.u U.lev) / 2}

/-- The cell of level `h` with index `j`, as a cube of level `h`. -/
@[expose] def cellCube (h : ℕ) (j : Fin d → ℤ) : LCube d :=
  if h = 0 then ⟨0, j, 1⟩ else ⟨h, fun k => (F.L (h - 1) : ℤ) * j k, F.L (h - 1)⟩

end Frame

/-- The closed cell `j` of the lattice of `U` lies in `t U`: `|j - c| + 1/2 ≤ t n / 2`. -/
@[expose] def CellIn (t : ℝ) (U : LCube d) (j : Fin d → ℤ) : Prop :=
  ∀ k, 2 * |(j k : ℝ) - U.c k| + 1 ≤ t * U.n

/-- The cells of the lattice of `U` (of level `lev - 1`) whose closed cube meets `4 U`. -/
@[expose] def near4 (U : LCube d) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun k => Finset.Icc (U.c k - 2 * U.n) (U.c k + 2 * U.n)

/-- The cells of the lattice of `U` lying in `t U` (for `t ≤ 4`). -/
@[expose] noncomputable def cellsIn (t : ℝ) (U : LCube d) : Finset (Fin d → ℤ) :=
  haveI := Classical.propDecidable
  (near4 U).filter (CellIn t U)

theorem mem_cellsIn {t : ℝ} (ht : t ≤ 4) {U : LCube d} {j : Fin d → ℤ} :
    j ∈ cellsIn t U ↔ CellIn t U j := by
  classical
  unfold cellsIn
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [near4, Fintype.mem_piFinset]
  intro k
  have h1 := h k
  have hn : (0 : ℝ) ≤ U.n := Nat.cast_nonneg _
  have h2 : |(j k : ℝ) - U.c k| ≤ 2 * U.n := by nlinarith only [h1, ht, hn, abs_nonneg ((j k : ℝ) - U.c k)]
  rw [Finset.mem_Icc]
  have := abs_le.mp h2
  constructor
  · have : ((U.c k - 2 * U.n : ℤ) : ℝ) ≤ j k := by push_cast; linarith only [this.1]
    exact_mod_cast this
  · have : (j k : ℝ) ≤ ((U.c k + 2 * U.n : ℤ) : ℝ) := by push_cast; linarith only [this.2]
    exact_mod_cast this

section geometry

variable (F : Frame d)

/-- A cell lying in `t U` is geometrically contained in the cube `t U`. -/
theorem momCell_subset_scaled {t : ℝ} {U : LCube d} {j : Fin d → ℤ} (h : CellIn t U j) :
    momCell (F.u U.lev) j ⊆ F.scaled t U := by
  have hu := F.u_pos U.lev
  rw [momCell_eq_pi hu]
  intro x hx k
  have hk := hx k (mem_univ k)
  have h1 := h k
  have habs := abs_le.mp (le_refl |(j k : ℝ) - U.c k|)
  rw [abs_le]
  have e1 : F.u U.lev * ((j k : ℝ) - 1 / 2) ≤ x k := hk.1
  have e2 : x k ≤ F.u U.lev * ((j k : ℝ) + 1 / 2) := hk.2
  have hb : |(j k : ℝ) - U.c k| ≤ (t * U.n - 1) / 2 := by linarith only [h1]
  have hb' := abs_le.mp hb
  have m1 := mul_le_mul_of_nonneg_left hb'.1 hu.le
  have m2 := mul_le_mul_of_nonneg_left hb'.2 hu.le
  constructor <;> nlinarith only [e1, e2, m1, m2, hu]

/-- The cell assigned to a point `p ∈ 2.4 U` lies in `2.5 U`, once `n ≥ 20`. -/
theorem cellOf_cellIn {U : LCube d} (hn : 20 ≤ U.n) {p : Vec d}
    (hp : p ∈ F.scaled (12 / 5) U) : CellIn (5 / 2) U (momCellIndex (F.u U.lev) p) := by
  have hu := F.u_pos U.lev
  intro k
  have hcell := (momCellIndex_eq_iff hu p _).mp rfl k
  have h1 := hp k
  have hn' : (20 : ℝ) ≤ U.n := by exact_mod_cast hn
  have e1 := hcell.1
  have e2 := hcell.2
  rw [abs_le] at h1
  have hh : |(momCellIndex (F.u U.lev) p k : ℝ) - U.c k| ≤ 12 / 5 * U.n / 2 + 1 / 2 := by
    rw [abs_le]
    constructor
    · nlinarith only [e2, h1.1, hu, hn']
    · nlinarith only [e1, h1.2, hu, hn']
  linarith only [hh, hn']

end geometry

end IsotropicDrift.Proofs.Moments6

end
