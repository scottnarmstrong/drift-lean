/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments2.Cells
public import IsotropicDrift.Proofs.Moments2.Root
public import IsotropicDrift.Proofs.Moments7.Chain
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The integer conditions of a comparison record are the printed geometry

A comparison record is written in grid units. Here `h = r_{i-1}` is the side of the child cells,
`a` the centre index and `ℓ = L_U` the ratio of the cube `U`, so that `U` has centre `h a` and
side `ℓ h`.

* `mom7_window_iff_meets`: the window is the set of cells meeting `4U` (Section 14);
* `mom7_cell_subset_iff_first`, `mom7_cell_subset_iff_stay`: the two conditions on a leg say that
  the first cell lies in `2.6U` and every cell in `2.5U` (Section 14);
* `mom7_step_two_top`: the cube `Q_top` of Step 2 is one of the top cubes of the records.
-/

public section

open Set PDE

namespace IsotropicDrift.Moments7

open IsotropicDrift.Construction

variable {d : ℕ}

/-- **The cells meeting `4U`** are those with `|q - a|_∞ ≤ 2ℓ`. -/
theorem mom7_window_iff_meets {h : ℝ} (hh : 0 < h) {a q : Fin d → ℤ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (momCell h q ∩ closure (cube (h • latticePoint a) (4 * ((ℓ : ℝ) * h)))).Nonempty ↔
      q ∈ mom7Window a ℓ := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hside : 0 < 4 * ((ℓ : ℝ) * h) :=
    mul_pos (by norm_num) (mul_pos (lt_of_lt_of_le one_pos hℓ') hh)
  rw [momCell_eq_pi hh, Foundations.ConstitutiveCore.closure_cube_eq_pi _ hside,
    mom7_mem_window]
  constructor
  · rintro ⟨x, hx1, hx2⟩ j
    have h1 := hx1 j (mem_univ j)
    have h2 : x j ∈ Icc (h * (a j : ℝ) - 4 * ((ℓ : ℝ) * h) / 2)
        (h * (a j : ℝ) + 4 * ((ℓ : ℝ) * h) / 2) := hx2 j (mem_univ j)
    have h3 : h * ((q j : ℝ) - a j) ≤ h * (2 * ℓ + 1 / 2) := by
      linarith only [h1.1, h2.2]
    have h4 : h * ((a j : ℝ) - q j) ≤ h * (2 * ℓ + 1 / 2) := by
      linarith only [h1.2, h2.1]
    have h5 := le_of_mul_le_mul_left h3 hh
    have h6 := le_of_mul_le_mul_left h4 hh
    have h7 : q j - a j < 2 * (ℓ : ℤ) + 1 := by
      have : (q j : ℝ) - a j < 2 * (ℓ : ℝ) + 1 := by linarith only [h5]
      exact_mod_cast this
    have h8 : a j - q j < 2 * (ℓ : ℤ) + 1 := by
      have : (a j : ℝ) - q j < 2 * (ℓ : ℝ) + 1 := by linarith only [h6]
      exact_mod_cast this
    rw [abs_le]
    omega
  · intro hq
    -- the point of the cell nearest to the centre of `U`
    set x : Vec d := fun j => max (h * ((q j : ℝ) - 1 / 2))
      (min (h * ((q j : ℝ) + 1 / 2)) (h * (a j : ℝ))) with hx
    have hlt (j : Fin d) : h * ((q j : ℝ) - 1 / 2) ≤ h * ((q j : ℝ) + 1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only) hh.le
    refine ⟨x, fun j _ => ⟨le_max_left _ _, max_le (hlt j) (min_le_left _ _)⟩, fun j _ => ?_⟩
    have h1 := abs_le.1 (hq j)
    have h2 : (q j : ℝ) - a j ≤ 2 * ℓ := by exact_mod_cast h1.2
    have h3 : -(2 * (ℓ : ℝ)) ≤ (q j : ℝ) - a j := by exact_mod_cast h1.1
    have h4 := mul_le_mul_of_nonneg_left h2 hh.le
    have h5 := mul_le_mul_of_nonneg_left h3 hh.le
    have h6 := mul_le_mul_of_nonneg_left hℓ' hh.le
    change max (h * ((q j : ℝ) - 1 / 2)) (min (h * ((q j : ℝ) + 1 / 2)) (h * (a j : ℝ))) ∈
      Icc (h * (a j : ℝ) - 4 * ((ℓ : ℝ) * h) / 2) (h * (a j : ℝ) + 4 * ((ℓ : ℝ) * h) / 2)
    constructor
    · refine le_trans ?_ (le_max_right _ _)
      exact le_min (by linarith only [h5, h6, hh]) (by linarith only [h6, hh])
    · refine max_le (by linarith only [h4, h6, hh]) ((min_le_right _ _).trans ?_)
      linarith only [h6, hh]

/-- A cell lies in the cube with centre `h a` and side `s ℓ h` exactly when
`|y - a|_∞ + 1/2 ≤ sℓ/2`. -/
theorem mom7_cell_subset_iff {h : ℝ} (hh : 0 < h) {a y : Fin d → ℤ} {s : ℝ} {ℓ : ℕ}
    (hs : 0 < s * ℓ) :
    momCell h y ⊆ closure (cube (h • latticePoint a) (s * ((ℓ : ℝ) * h))) ↔
      ∀ j, |(y j : ℝ) - a j| + 1 / 2 ≤ s * ℓ / 2 := by
  have hside : 0 < s * ((ℓ : ℝ) * h) := by
    rw [← mul_assoc]
    exact mul_pos hs hh
  rw [momCell_eq_pi hh, Foundations.ConstitutiveCore.closure_cube_eq_pi _ hside]
  have hlt (j : Fin d) : h * ((y j : ℝ) - 1 / 2) ≤ h * ((y j : ℝ) + 1 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only) hh.le
  constructor
  · intro hsub j
    have hlo : (fun i => h * ((y i : ℝ) - 1 / 2)) ∈
        univ.pi fun i => Icc (h * ((y i : ℝ) - 1 / 2)) (h * ((y i : ℝ) + 1 / 2)) :=
      fun i _ => ⟨le_rfl, hlt i⟩
    have hhi : (fun i => h * ((y i : ℝ) + 1 / 2)) ∈
        univ.pi fun i => Icc (h * ((y i : ℝ) - 1 / 2)) (h * ((y i : ℝ) + 1 / 2)) :=
      fun i _ => ⟨hlt i, le_rfl⟩
    have h1 : h * ((y j : ℝ) - 1 / 2) ∈ Icc (h * (a j : ℝ) - s * ((ℓ : ℝ) * h) / 2)
        (h * (a j : ℝ) + s * ((ℓ : ℝ) * h) / 2) := hsub hlo j (mem_univ j)
    have h2 : h * ((y j : ℝ) + 1 / 2) ∈ Icc (h * (a j : ℝ) - s * ((ℓ : ℝ) * h) / 2)
        (h * (a j : ℝ) + s * ((ℓ : ℝ) * h) / 2) := hsub hhi j (mem_univ j)
    have h3 : h * ((a j : ℝ) - y j + 1 / 2) ≤ h * (s * ℓ / 2) := by
      linarith only [h1.1]
    have h4 : h * ((y j : ℝ) - a j + 1 / 2) ≤ h * (s * ℓ / 2) := by
      linarith only [h2.2]
    have h5 := le_of_mul_le_mul_left h3 hh
    have h6 := le_of_mul_le_mul_left h4 hh
    rw [← le_sub_iff_add_le, abs_le]
    exact ⟨by linarith only [h5], by linarith only [h6]⟩
  · intro hy x hx j _
    have h1 := hx j (mem_univ j)
    have h2 := hy j
    rw [← le_sub_iff_add_le, abs_le] at h2
    have h3 := mul_le_mul_of_nonneg_left h2.1 hh.le
    have h4 := mul_le_mul_of_nonneg_left h2.2 hh.le
    change x j ∈ Icc (h * (a j : ℝ) - s * ((ℓ : ℝ) * h) / 2)
      (h * (a j : ℝ) + s * ((ℓ : ℝ) * h) / 2)
    exact ⟨by linarith only [h1.1, h3], by linarith only [h1.2, h4]⟩

/-- The first-cell condition of a leg: the cell lies in `2.6U`. -/
theorem mom7_cell_subset_iff_first {h : ℝ} (hh : 0 < h) {a y : Fin d → ℤ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    momCell h y ⊆ closure (cube (h • latticePoint a) (13 / 5 * ((ℓ : ℝ) * h))) ↔
      ∀ j, 10 * |y j - a j| + 5 ≤ 13 * (ℓ : ℤ) := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [mom7_cell_subset_iff hh (mul_pos (by norm_num) hℓ')]
  refine forall_congr' fun j => ?_
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  constructor <;> intro h1 <;> linarith only [h1]

/-- The staying condition of a leg: the cell lies in `2.5U`. -/
theorem mom7_cell_subset_iff_stay {h : ℝ} (hh : 0 < h) {a y : Fin d → ℤ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    momCell h y ⊆ closure (cube (h • latticePoint a) (5 / 2 * ((ℓ : ℝ) * h))) ↔
      ∀ j, 4 * |y j - a j| + 2 ≤ 5 * (ℓ : ℤ) := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [mom7_cell_subset_iff hh (mul_pos (by norm_num) hℓ')]
  refine forall_congr' fun j => ?_
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  constructor <;> intro h1 <;> linarith only [h1]

/-- **The cube of Step 2 is a top cube of the records**: with `h = r_{b-5}`, the cube with centre
`momTopCenter h y` and side `momTopSide h u` belongs to `mom7Top` when its side ratio is in
`[10⁴√d, L_{b-5}]` (as in `mom_root`) and its centre is within `4 r_b` of `z`. -/
theorem mom7_step_two_top (p : ConstructionParams d) (k : ℕ) (z : Fin d → ℤ) (y : Vec d)
    {u : ℝ} (hu : 0 ≤ u)
    (hlo : 10 ^ 4 * Real.sqrt d ≤ momTopSide (p.S.r k) u / p.S.r k)
    (hhi : momTopSide (p.S.r k) u / p.S.r k ≤ p.S.bigL k)
    (hz : ∀ j, |momTopCenter (p.S.r k) y j - (z j : ℝ)| ≤ 4 * p.S.r (k + 5)) :
    ∃ top ∈ mom7Top p k z,
      p.S.r k • latticePoint top.1 = momTopCenter (p.S.r k) y ∧
        (2 * (top.2 : ℝ) + 1) * p.S.r k = momTopSide (p.S.r k) u := by
  have hr := hierarchy_radius_pos p.S k
  obtain ⟨M, hM⟩ := (momTopSide_spec hr hu).1
  have hdiv : momTopSide (p.S.r k) u / p.S.r k = 2 * (M : ℝ) + 1 := by
    rw [hM, mul_div_cancel_right₀ _ hr.ne']
  refine ⟨(fun j => round (y j / p.S.r k), M), ?_, rfl, hM.symm⟩
  rw [mom7Top, mom7_mem_topSet hr]
  refine ⟨hz, hdiv ▸ hlo, ?_⟩
  rw [hdiv, ← mom7_L_eq_bigL] at hhi
  exact_mod_cast hhi

end IsotropicDrift.Moments7

end
