/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Geometry of triadic cubes
(the cube volume formula).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.DriftLimit

variable {d : ℕ}

theorem isOpen_cube (x : PDE.Vec d) (R : ℝ) : IsOpen (cube x R) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem volume_cube (x : PDE.Vec d) (R : ℝ) :
    volume (cube x R) = ENNReal.ofReal R ^ d := by
  rw [cube, Real.volume_pi_Ioo]
  simp only [show ∀ i : Fin d, x i + R / 2 - (x i - R / 2) = R
    from fun i => by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem cube_subset_cube (x : PDE.Vec d) {R S : ℝ} (h : R ≤ S) :
    cube x R ⊆ cube x S := by
  intro y hy i hi
  obtain ⟨hl, hu⟩ := hy i hi
  exact ⟨lt_of_le_of_lt (by linarith only [h]) hl, lt_of_lt_of_le hu (by linarith only [h])⟩

theorem exponent_ne_zero (hd : 0 < d) : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast (Nat.mul_pos (by decide : 0 < 2) hd).ne'

theorem exponent_toReal (d : ℕ) : (((2 * d : ℕ) : ℝ≥0∞)).toReal = 2 * (d : ℝ) := by
  rw [ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat]

theorem volume_cube_rpow (hd : 0 < d) (x : PDE.Vec d) {R : ℝ} (hR : 0 < R) :
    volume (cube x R) ^ ((2 * (d : ℝ))⁻¹) = ENNReal.ofReal (R ^ (1 / 2 : ℝ)) := by
  rw [volume_cube, ← ENNReal.rpow_natCast_mul, show (d : ℝ) * (2 * (d : ℝ))⁻¹ = 1 / 2 by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp]
  exact (ENNReal.ofReal_rpow_of_nonneg hR.le (by norm_num : (0 : ℝ) ≤ 1 / 2))

/-- A cubical grid with an odd number of cells in each direction has integer centers
when the grid side length and its center are integral. -/
@[expose] def tileCenter (z : Fin d → ℤ) (l q : ℕ) (j : Fin d → Fin (2 * q + 1)) :
    Fin d → ℤ :=
  fun i => z i + ((j i : ℤ) - q) * (3 : ℤ) ^ l

theorem cube_ae_le_tiles (z : Fin d → ℤ) (l q : ℕ) :
    cube (latticePoint z) (((2 * q + 1 : ℕ) : ℝ) * 3 ^ l) ≤ᵐ[volume]
      ⋃ j : Fin d → Fin (2 * q + 1), cube (latticePoint (tileCenter z l q j)) (3 ^ l) := by
  let S : ℝ := 3 ^ l
  have hS : 0 < S := by dsimp [S]; positivity
  let left (i : Fin d) := latticePoint z i - ((2 * q + 1 : ℕ) : ℝ) * S / 2
  have hplanes : ∀ᵐ x : PDE.Vec d ∂volume, ∀ (i : Fin d) (k : ℤ),
      x i ≠ left i + k * S :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
      Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i _
  filter_upwards [hplanes] with x hx hxU
  let y (i : Fin d) := (x i - left i) / S
  have hy (i : Fin d) : 0 < y i ∧ y i < ((2 * q + 1 : ℕ) : ℝ) := by
    obtain ⟨ha, hb⟩ := hxU i (mem_univ i)
    change left i < x i at ha
    change x i < latticePoint z i + ((2 * q + 1 : ℕ) : ℝ) * S / 2 at hb
    refine ⟨div_pos (sub_pos.mpr ha) hS, (div_lt_iff₀ hS).2 ?_⟩
    dsimp [left]
    linarith only [hb]
  have hk (i : Fin d) : 0 ≤ ⌊y i⌋ ∧ ⌊y i⌋ < (2 * q + 1 : ℕ) := by
    refine ⟨Int.floor_nonneg.mpr (hy i).1.le, ?_⟩
    exact Int.floor_lt.mpr (by exact_mod_cast (hy i).2)
  let j (i : Fin d) : Fin (2 * q + 1) :=
    ⟨⌊y i⌋.toNat, by have hi := hk i; omega⟩
  have hj (i : Fin d) : (j i : ℤ) = ⌊y i⌋ := Int.toNat_of_nonneg (hk i).1
  refine mem_iUnion.mpr ⟨j, fun i _ => ?_⟩
  have hb (i : Fin d) : latticePoint (tileCenter z l q j) i - S / 2 =
      left i + (⌊y i⌋ : ℝ) * S := by
    simp only [latticePoint, tileCenter, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, hj, Int.cast_natCast, left, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    change _ = _ + _ * (3 : ℝ) ^ l
    dsimp [S]
    ring
  have hlow := (le_div_iff₀ hS).1 (Int.floor_le (y i))
  have hhigh := (div_lt_iff₀ hS).1 (Int.lt_floor_add_one (y i))
  change latticePoint (tileCenter z l q j) i - S / 2 < x i ∧
    x i < latticePoint (tileCenter z l q j) i + S / 2
  rw [hb]
  exact ⟨lt_of_le_of_ne (by linarith only [hlow]) (Ne.symm (hx i _)),
    by linarith only [hb i, hhigh]⟩

end IsotropicDrift.DriftLimit
