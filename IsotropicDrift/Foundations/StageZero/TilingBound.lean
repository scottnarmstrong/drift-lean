/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DriftLimit.CubeTiling
public import IsotropicDrift.Frozen.Defs.CoarseGrainedMatrix
public import Mathlib.Analysis.Matrix.Order
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.SubadditiveMatrix
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # Subadditivity on the stage-zero tiling -/

public section

open MeasureTheory Matrix
open scoped MatrixOrder

namespace IsotropicDrift.StageZero

open Foundations DriftLimit

variable {d : ℕ}

private theorem tile_center_apply (z : Fin d → ℤ) (m q : ℕ) (j : Fin d → Fin (2 * q + 1))
    (i : Fin d) :
    latticePoint (tileCenter z m q j) i = (z i : ℝ) + ((j i : ℕ) - (q : ℝ)) * 3 ^ m := by
  simp only [latticePoint, tileCenter, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, Int.cast_ofNat]

private theorem tile_subset (z : Fin d → ℤ) (m q : ℕ) (j : Fin d → Fin (2 * q + 1)) :
    cube (latticePoint (tileCenter z m q j)) (3 ^ m) ⊆
      cube (latticePoint z) (((2 * q + 1 : ℕ) : ℝ) * 3 ^ m) := by
  intro x hx i hi
  have hH : 0 < (3 : ℝ) ^ m := by positivity
  have h := hx i hi
  change latticePoint (tileCenter z m q j) i - 3 ^ m / 2 < x i ∧
    x i < latticePoint (tileCenter z m q j) i + 3 ^ m / 2 at h
  rw [tile_center_apply] at h
  have hlo : 0 ≤ ((j i : ℕ) : ℝ) * 3 ^ m := by positivity
  have hhi : ((j i : ℕ) : ℝ) * 3 ^ m ≤ (2 * (q : ℝ)) * 3 ^ m := by
    apply mul_le_mul_of_nonneg_right _ hH.le
    exact_mod_cast (show (j i : ℕ) ≤ 2 * q by have := (j i).isLt; omega)
  change (z i : ℝ) - (((2 * q + 1 : ℕ) : ℝ) * 3 ^ m) / 2 < x i ∧
    x i < (z i : ℝ) + (((2 * q + 1 : ℕ) : ℝ) * 3 ^ m) / 2
  push_cast
  exact ⟨by linarith only [h.1, hlo], by linarith only [h.2, hhi]⟩

private theorem tile_disjoint (z : Fin d → ℤ) (m q : ℕ) :
    Pairwise (fun j j' : Fin d → Fin (2 * q + 1) =>
      Disjoint (cube (latticePoint (tileCenter z m q j)) (3 ^ m))
        (cube (latticePoint (tileCenter z m q j')) (3 ^ m))) := by
  intro j j' hne
  apply Set.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨i, hi⟩ : ∃ i, j i ≠ j' i := by
    by_contra! h
    exact hne (funext h)
  have hH : 0 ≤ (3 : ℝ) ^ m := by positivity
  have h := hx i (Set.mem_univ i)
  have h' := hx' i (Set.mem_univ i)
  change latticePoint (tileCenter z m q j) i - 3 ^ m / 2 < x i ∧
    x i < latticePoint (tileCenter z m q j) i + 3 ^ m / 2 at h
  change latticePoint (tileCenter z m q j') i - 3 ^ m / 2 < x i ∧
    x i < latticePoint (tileCenter z m q j') i + 3 ^ m / 2 at h'
  rw [tile_center_apply] at h h'
  rcases lt_or_gt_of_ne hi with hi | hi
  · have hle : ((j i : ℕ) : ℝ) + 1 ≤ (j' i : ℕ) := by exact_mod_cast hi
    linarith only [h.2, h'.1, mul_le_mul_of_nonneg_right hle hH]
  · have hle : ((j' i : ℕ) : ℝ) + 1 ≤ (j i : ℕ) := by exact_mod_cast hi
    linarith only [h'.2, h.1, mul_le_mul_of_nonneg_right hle hH]

/-- The tiled-matrix upper bound in Section 10, in terms of the
weighted average of the tiles. The parent has 2q + 1 tiles on each side and each
tile has side 3^m. -/
theorem coarse_le_tile_average (z : Fin d → ℤ) (m q : ℕ) (a : PDE.Vec d → PDE.Mat d)
    (hU : IsCGData (cube (latticePoint z) (((2 * q + 1 : ℕ) : ℝ) * 3 ^ m)) a)
    (hV : ∀ j : Fin d → Fin (2 * q + 1),
      IsCGData (cube (latticePoint (tileCenter z m q j)) (3 ^ m)) a) :
    coarseGrainedMatrix _ a hU ≤
      (((2 * q + 1 : ℕ) : ℝ) ^ d)⁻¹ • ∑ j, coarseGrainedMatrix _ a (hV j) := by
  let U := cube (latticePoint z) (((2 * q + 1 : ℕ) : ℝ) * 3 ^ m)
  let V (j : Fin d → Fin (2 * q + 1)) := cube (latticePoint (tileCenter z m q j)) (3 ^ m)
  obtain ⟨ho, hb, μ, M, hell⟩ := isCGData_iff_exists_ellipticOn.mp hU
  have h := coarseGrained_le_sum_posSemidef (V := V) ho hb hell
    (fun _ => isOpen_cube _ _) (tile_subset z m q) (tile_disjoint z m q)
    (ae_le_set.mp (cube_ae_le_tiles z m q))
    ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec hU).1)
    (fun j => (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec (hV j)).1)
  apply Matrix.le_iff.mpr
  have hvol (j : Fin d → Fin (2 * q + 1)) :
      volume.real (V j) / volume.real U = (((2 * q + 1 : ℕ) : ℝ) ^ d)⁻¹ := by
    have hH : 0 < (3 : ℝ) ^ m := by positivity
    have hK : 0 < ((2 * q + 1 : ℕ) : ℝ) := by positivity
    simp only [V, U, Measure.real, volume_cube, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hH.le, ENNReal.toReal_ofReal (mul_nonneg hK.le hH.le), mul_pow]
    field_simp
  change ((∑ j, (volume.real (V j) / volume.real U) • coarseGrainedMatrix _ a (hV j)) -
    coarseGrainedMatrix _ a hU).PosSemidef at h
  simp_rw [hvol] at h
  rw [← Finset.smul_sum] at h
  exact h

end IsotropicDrift.StageZero
