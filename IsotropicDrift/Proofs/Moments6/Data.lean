/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.Cube
public import IsotropicDrift.Foundations.GeomTopo.BoxMerge
import Mathlib.Tactic.Linarith

/-! # Marks, fills, good sets and targets of a cube (Section 14, Step 4)

`Env` collects what the tree of Step 5 reads from the random environment at the date `b`:
the function `f = log ρ_b`, the marked cells of each level (Step 3), the sets `Ω_h`
(complements of the enlarged holes), and the weights `ψ_U(u)`.

For a cube `U` of level `i` and `h = i - 1`:

* `marks U`: the marked cells of level `h` meeting `4U`, `m U` their number (`m(U)`);
* `groups U`, `hullSet U` (`H_U`): the fills are replaced by merged box hulls;
  `groups U` is a partition of `marks U` into groups with pairwise disjoint bounding boxes
  (`isBoxHulls_groups`);
* `goodSet U` (`G_U = (2.6U ∖ H_U) ∩ Ω_h`), `fCells U` (the cells `F` of `2.6U` meeting `H_U`);
* `Dense U` iff `m(U) > L_U/(100√d)`; `targets U`: all cells of `U` if `U` is dense, the cells
  of `U` missing `H_U` if `U` is sparse.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

/-- What the tree of comparisons reads from the environment at the date `b`. -/
structure Env (d : ℕ) where
  /-- the scales -/
  fr : Frame d
  /-- the function `f = log ρ_b` -/
  f : Vec d → ℝ
  /-- the cell of level `h` with index `j` is marked -/
  marked : ℕ → (Fin d → ℤ) → Prop
  /-- the set `Ω_h` -/
  Ω : ℕ → Set (Vec d)
  /-- `ψ h j = ∑_{j' = h}^{b-1} r_h ‖Δ_{j'}‖_{L^{2d}(4 u)}` for the cell `u` of level `h` and
  index `j` -/
  ψ : ℕ → (Fin d → ℤ) → ℝ

namespace Env

variable (E : Env d)

/-- The centers `r_h j` of the cells of the lattice of `U`. -/
@[expose] def center (U : LCube d) (j : Fin d → ℤ) : Vec d := fun k => E.fr.u U.lev * j k

/-- The marked cells of level `lev - 1` meeting `4U`. -/
@[expose] noncomputable def marks (U : LCube d) : Finset (Fin d → ℤ) :=
  haveI := Classical.propDecidable
  (near4 U).filter (E.marked (U.lev - 1))

/-- The number `m(U)` of marked cells meeting `4U`. -/
@[expose] noncomputable def m (U : LCube d) : ℕ := (E.marks U).card

/-- The maximal groups of marked cubes `1.5 q`, `q ∈ marks U`, with disjoint bounding boxes. -/
@[expose] noncomputable def groups (U : LCube d) : Finset (Finset (Fin d → ℤ)) :=
  (exists_isBoxHulls (r := E.fr.u U.lev) (E.center U) (E.marks U)).choose

theorem isBoxHulls_groups (U : LCube d) :
    IsBoxHulls (E.fr.u U.lev) (E.center U) (E.marks U) (E.groups U) :=
  (exists_isBoxHulls (r := E.fr.u U.lev) (E.center U) (E.marks U)).choose_spec

/-- The union `H_U` of the fills of the marked cells. -/
@[expose] def hullSet (U : LCube d) : Set (Vec d) :=
  ⋃ G ∈ E.groups U, boxHull (E.fr.u U.lev) (E.center U) G

/-- The good set `G_U = (2.6U ∖ H_U) ∩ Ω_h`. -/
@[expose] def goodSet (U : LCube d) : Set (Vec d) :=
  (E.fr.scaled (13 / 5) U \ E.hullSet U) ∩ E.Ω (U.lev - 1)

/-- The cells of `2.6U` that meet `H_U`. -/
@[expose] noncomputable def fCells (U : LCube d) : Finset (Fin d → ℤ) :=
  haveI := Classical.propDecidable
  (cellsIn (13 / 5) U).filter fun j => (momCell (E.fr.u U.lev) j ∩ E.hullSet U).Nonempty

/-- `U` is dense: `m(U) > L_U / (100 √d)`; otherwise sparse. -/
@[expose] def Dense (U : LCube d) : Prop :=
  (U.n : ℝ) / (100 * Real.sqrt d) < E.m U

/-- The targets: all cells of `U` if dense, the cells of `U` missing `H_U` if sparse. -/
@[expose] noncomputable def targets (U : LCube d) : Finset (Fin d → ℤ) :=
  haveI := Classical.propDecidable
  if E.Dense U then cellsIn 1 U
  else (cellsIn 1 U).filter fun j => Disjoint (momCell (E.fr.u U.lev) j) (E.hullSet U)

theorem mem_fCells_iff {U : LCube d} {j : Fin d → ℤ} :
    j ∈ E.fCells U ↔ CellIn (13 / 5) U j ∧ (momCell (E.fr.u U.lev) j ∩ E.hullSet U).Nonempty := by
  classical
  unfold fCells
  rw [Finset.mem_filter, mem_cellsIn (by norm_num)]

theorem targets_subset (U : LCube d) : E.targets U ⊆ cellsIn 1 U := by
  classical
  unfold targets
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.filter_subset _ _

theorem Dense.targets_eq {U : LCube d} (h : E.Dense U) : E.targets U = cellsIn 1 U := by
  classical
  unfold targets
  rw [ite_eq_left h]

theorem mem_targets_of_not_dense {U : LCube d} {j : Fin d → ℤ} (h : ¬E.Dense U) :
    j ∈ E.targets U ↔ CellIn 1 U j ∧ Disjoint (momCell (E.fr.u U.lev) j) (E.hullSet U) := by
  classical
  unfold targets
  rw [ite_eq_right h, Finset.mem_filter, mem_cellsIn (by norm_num)]

end Env

end IsotropicDrift.Proofs.Moments6

end
