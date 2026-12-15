/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.LatticePoint
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# The cells of Step 3 (Section 14)

The cells of level `k` are the closed cubes `x + r_k □̄₀`, `x ∈ r_kℤ^d`, written
`momCell r_k j` with `x = r_k j`. A closed cube whose side is an odd multiple `(2M+1)h` of `h`,
centred on `hℤ^d`, is tiled by the cells of side `h`; this covers both a cell of level `k+1`
(`r_{k+1}/r_k` is a power of `3`) and `Q_top`. The fixed convention assigns to `x` the cell with
index `⌊x_i/h + 1/2⌋`, and these assignments are nested.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The closed cell of side `h` with index `j`: `h j + h □̄₀`. -/
@[expose] def momCell (h : ℝ) (j : Fin d → ℤ) : Set (Vec d) :=
  closure (cube (h • latticePoint j) h)

/-- The fixed convention: the index of the cell of side `h` assigned to `x`. -/
@[expose] noncomputable def momCellIndex (h : ℝ) (x : Vec d) : Fin d → ℤ :=
  fun i => ⌊x i / h + 1 / 2⌋

/-- A closed cell as a product of intervals. -/
theorem momCell_eq_pi {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) :
    momCell h j = univ.pi fun i => Icc (h * ((j i : ℝ) - 1 / 2)) (h * ((j i : ℝ) + 1 / 2)) := by
  rw [momCell, Foundations.ConstitutiveCore.closure_cube_eq_pi _ hh]
  refine pi_congr rfl fun i _ => ?_
  change Icc (h * (j i : ℝ) - h / 2) (h * (j i : ℝ) + h / 2) = _
  congr 1 <;> ring

/-- A point lies in the half-open cell with index `j` exactly when its index is `j`. -/
theorem momCellIndex_eq_iff {h : ℝ} (hh : 0 < h) (x : Vec d) (j : Fin d → ℤ) :
    momCellIndex h x = j ↔
      ∀ i, h * ((j i : ℝ) - 1 / 2) ≤ x i ∧ x i < h * ((j i : ℝ) + 1 / 2) := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  unfold momCellIndex
  rw [Int.floor_eq_iff]
  have hx : x i = h * (x i / h) := (mul_div_cancel₀ _ hh.ne').symm
  constructor
  · rintro ⟨h1, h2⟩
    have a := mul_le_mul_of_nonneg_left (show (j i : ℝ) - 1 / 2 ≤ x i / h by
      linarith only [h1]) hh.le
    have b := mul_lt_mul_of_pos_left (show x i / h < (j i : ℝ) + 1 / 2 by
      linarith only [h2]) hh
    rw [← hx] at a b
    exact ⟨a, b⟩
  · rintro ⟨h1, h2⟩
    rw [hx] at h1 h2
    have a := le_of_mul_le_mul_left h1 hh
    have b := lt_of_mul_lt_mul_left h2 hh.le
    exact ⟨by linarith only [a], by linarith only [b]⟩

/-- Every point lies in the closed cell assigned to it. -/
theorem mom_mem_cell_index {h : ℝ} (hh : 0 < h) (x : Vec d) :
    x ∈ momCell h (momCellIndex h x) := by
  rw [momCell_eq_pi hh]
  intro i _
  have hi := (momCellIndex_eq_iff hh x _).mp rfl i
  exact ⟨hi.1, hi.2.le⟩

/-- **Tiling.** The closed cube of side `(2M+1)h` centred at `h c` is the union of the closed
cells of side `h` with indices within `M` of `c`. -/
theorem mom_cube_tiled {h : ℝ} (hh : 0 < h) (c : Fin d → ℤ) (M : ℕ) :
    closure (cube (h • latticePoint c) ((2 * (M : ℝ) + 1) * h)) =
      ⋃ j ∈ {j : Fin d → ℤ | ∀ i, |j i - c i| ≤ (M : ℤ)}, momCell h j := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hside : 0 < (2 * (M : ℝ) + 1) * h := mul_pos (by linarith only [hM]) hh
  rw [Foundations.ConstitutiveCore.closure_cube_eq_pi _ hside]
  have hlo (i : Fin d) : (h • latticePoint c) i - (2 * (M : ℝ) + 1) * h / 2 =
      h * ((c i : ℝ) - M - 1 / 2) := by
    change h * (c i : ℝ) - _ = _; ring
  have hhi (i : Fin d) : (h • latticePoint c) i + (2 * (M : ℝ) + 1) * h / 2 =
      h * ((c i : ℝ) + M + 1 / 2) := by
    change h * (c i : ℝ) + _ = _; ring
  ext x
  constructor
  · intro hx
    set j : Fin d → ℤ := fun i => min (c i + M) (momCellIndex h x i) with hj
    have hxi (i : Fin d) : h * ((c i : ℝ) - M - 1 / 2) ≤ x i ∧
        x i ≤ h * ((c i : ℝ) + M + 1 / 2) := by
      have h' : x i ∈ Icc ((h • latticePoint c) i - (2 * (M : ℝ) + 1) * h / 2)
          ((h • latticePoint c) i + (2 * (M : ℝ) + 1) * h / 2) := hx i (mem_univ i)
      rw [hlo, hhi] at h'
      exact h'
    have hfloor (i : Fin d) : c i - M ≤ momCellIndex h x i := by
      refine Int.le_floor.mpr ?_
      have h1 := (hxi i).1
      rw [← mul_div_cancel₀ (x i) hh.ne'] at h1
      have h2 := le_of_mul_le_mul_left h1 hh
      push_cast
      linarith only [h2]
    refine mem_iUnion₂.mpr ⟨j, fun i => ?_, ?_⟩
    · have h1 := hfloor i
      change |min (c i + M) (momCellIndex h x i) - c i| ≤ (M : ℤ)
      rw [abs_le]
      omega
    · rw [momCell_eq_pi hh]
      intro i _
      have hcell := (momCellIndex_eq_iff hh x _).mp rfl i
      change h * (((min (c i + M) (momCellIndex h x i) : ℤ) : ℝ) - 1 / 2) ≤ x i ∧
        x i ≤ h * (((min (c i + M) (momCellIndex h x i) : ℤ) : ℝ) + 1 / 2)
      rcases le_total (momCellIndex h x i) (c i + M) with hle | hle
      · rw [min_eq_right hle]
        exact ⟨hcell.1, hcell.2.le⟩
      · rw [min_eq_left hle]
        refine ⟨le_trans ?_ hcell.1, ?_⟩
        · refine mul_le_mul_of_nonneg_left ?_ hh.le
          have : ((c i + M : ℤ) : ℝ) ≤ (momCellIndex h x i : ℝ) := by exact_mod_cast hle
          linarith only [this]
        · push_cast
          exact (hxi i).2
  · intro hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    rw [momCell_eq_pi hh] at hxj
    intro i _
    change x i ∈ Icc ((h • latticePoint c) i - (2 * (M : ℝ) + 1) * h / 2)
      ((h • latticePoint c) i + (2 * (M : ℝ) + 1) * h / 2)
    rw [hlo, hhi]
    have h1 := hxj i (mem_univ i)
    have h2 := abs_le.mp (hj i)
    have h3 : (c i : ℝ) - M ≤ j i := by
      have : c i - (M : ℤ) ≤ j i := by omega
      exact_mod_cast this
    have h4 : (j i : ℝ) ≤ c i + M := by
      have : j i ≤ c i + (M : ℤ) := by omega
      exact_mod_cast this
    exact ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith only [h3]) hh.le) h1.1,
      le_trans h1.2 (mul_le_mul_of_nonneg_left (by linarith only [h4]) hh.le)⟩

/-- The convention is nested: with side ratio `2M+1`, the coarse index of `x` is determined by
its fine index. -/
theorem momCellIndex_nested {h : ℝ} (hh : 0 < h) (M : ℕ) (x : Vec d) (i : Fin d) :
    momCellIndex ((2 * (M : ℝ) + 1) * h) x i =
      (momCellIndex h x i + M) / (2 * (M : ℤ) + 1) := by
  unfold momCellIndex
  have hL : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have he : x i / ((2 * (M : ℝ) + 1) * h) + 1 / 2 =
      (x i / h + 1 / 2 + M) / ((2 * M + 1 : ℕ) : ℝ) := by
    have := hL.ne'
    have := hh.ne'
    push_cast
    field_simp
    ring
  rw [he, Int.floor_div_natCast, Int.floor_add_natCast]
  push_cast
  rfl

/-- The side ratio `L_k = r_{k+1}/r_k` is an odd natural number. -/
theorem mom_ratio_odd {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (k : ℕ) : ∃ M : ℕ, S.r (k + 1) = (2 * (M : ℝ) + 1) * S.r k := by
  have hmono := hierarchy_radius_mono S (Nat.le_succ k)
  have hm : S.m k ≤ S.m (k + 1) := by
    unfold ScaleParameters.r at hmono
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp hmono
  have hodd : Odd (3 ^ (S.m (k + 1) - S.m k) : ℕ) := (by decide : Odd 3).pow
  obtain ⟨M, hM⟩ := hodd
  refine ⟨M, ?_⟩
  have hM' : (3 : ℝ) ^ (S.m (k + 1) - S.m k) = 2 * (M : ℝ) + 1 := by exact_mod_cast hM
  unfold ScaleParameters.r
  rw [← hM', ← pow_add, Nat.sub_add_cancel hm]

/-- The cells of level `k` tile every cell of level `k + 1`. -/
theorem mom_level_tiled {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (k : ℕ) (j : Fin d → ℤ) : ∃ M : ℕ, S.r (k + 1) = (2 * (M : ℝ) + 1) * S.r k ∧
      momCell (S.r (k + 1)) j =
        ⋃ i ∈ {i : Fin d → ℤ | ∀ a, |i a - (2 * (M : ℤ) + 1) * j a| ≤ (M : ℤ)},
          momCell (S.r k) i := by
  obtain ⟨M, hM⟩ := mom_ratio_odd S k
  refine ⟨M, hM, ?_⟩
  have h := mom_cube_tiled (hierarchy_radius_pos S k)
    (fun a => (2 * (M : ℤ) + 1) * j a) M
  rw [← h, momCell]
  have he : S.r (k + 1) • latticePoint j =
      S.r k • latticePoint (fun a => (2 * (M : ℤ) + 1) * j a) := by
    funext a
    change S.r (k + 1) * (j a : ℝ) = S.r k * (((2 * (M : ℤ) + 1) * j a : ℤ) : ℝ)
    rw [hM]
    push_cast
    ring
  rw [he, ← hM]

end IsotropicDrift.Construction

end
