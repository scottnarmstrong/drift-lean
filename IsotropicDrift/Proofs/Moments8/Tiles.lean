/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DriftLimit.CubeTiling
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import IsotropicDrift.Foundations.DriftLimit.CubeNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Tiling an integer-centered cube of any side (Section 14, `e.mom.sizes`)

"Tile an integer-centered cube `Q'` of side `ℓ` by the at most `3^d max(1, ℓ/r_j)^d` cubes
`x + r_j □₀`, `x ∈ x_{Q'} + r_j ℤ^d`, meeting it."  `Foundations/DriftLimit/MomentCubes` does this
for sides that are odd multiples of the tile side; here the side `ℓ` is arbitrary, and the tiles are
those of the `(2q+1)^d` grid that covers `cube z ℓ` as soon as `ℓ ≤ (2q+1) 3^m`.  The result is the
pointwise hypothesis `hcover` of `comparison_sizes`:
`‖v‖_{L̲^{2d}(Q')}^{2d} ≤ (r/ℓ)^d ∑_tiles ‖v‖_{L̲^{2d}(tile)}^{2d}`.
-/

public section

open MeasureTheory Set IsotropicDrift.DriftLimit
open scoped ENNReal

namespace IsotropicDrift.Moments8

variable {d : ℕ}

/-- `‖f‖_{L̲^{2d}(U)}^{2d}` is the average of `|f|^{2d}` over `U`. -/
theorem mom8_avgLpNorm_pow (hd : 0 < d) (U : Set (PDE.Vec d))
    {f : PDE.Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U)) :
    avgLpNorm (2 * d : ℕ) U f ^ (2 * (d : ℝ)) =
      (volume U)⁻¹ * ∫⁻ x in U, ‖f x‖ₑ ^ (2 * (d : ℝ)) := by
  unfold avgLpNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (exponent_ne_zero hd) (ENNReal.natCast_ne_top _)
    (hf.smul_measure _), exponent_toReal, one_div, ENNReal.rpow_inv_rpow (by positivity),
    lintegral_smul_measure, smul_eq_mul]

/-- The odd grid size covering a cube of side `ℓ` by tiles of side `s`: there is `q` with
`ℓ ≤ (2q+1) s` and `2q+1 ≤ 3 max(1, ℓ/s)`. -/
theorem mom8_exists_grid {s ℓ : ℝ} (hs : 0 < s) (hℓ : 0 < ℓ) :
    ∃ q : ℕ, ℓ ≤ ((2 * q + 1 : ℕ) : ℝ) * s ∧
      ((2 * q + 1 : ℕ) : ℝ) ≤ 3 * max 1 (ℓ / s) := by
  set x : ℝ := ℓ / s with hx
  have hx0 : 0 < x := div_pos hℓ hs
  have hℓx : ℓ = x * s := by rw [hx]; field_simp
  by_cases h1 : x ≤ 1
  · refine ⟨0, ?_, ?_⟩
    · simp only [mul_zero, zero_add, Nat.cast_one, one_mul]
      rw [hℓx]; nlinarith only [h1, hs]
    · simp only [mul_zero, zero_add, Nat.cast_one]
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (le_max_left 1 x) (by norm_num))
  · replace h1 := not_le.mp h1
    refine ⟨⌈(x - 1) / 2⌉₊, ?_, ?_⟩
    · have h := Nat.le_ceil ((x - 1) / 2)
      push_cast
      rw [hℓx]
      refine mul_le_mul_of_nonneg_right ?_ hs.le
      linarith only [h]
    · have h := Nat.ceil_lt_add_one (show 0 ≤ (x - 1) / 2 by linarith only [h1])
      push_cast
      rw [max_eq_right h1.le]
      linarith only [h, h1]

/-- The cover of `cube z ℓ` by the tiles of the `(2q+1)^d` grid, in normalized norms. -/
theorem mom8_avgLp_pow_le_tiles (hd : 0 < d) (z : Fin d → ℤ) (m q : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hℓq : ℓ ≤ ((2 * q + 1 : ℕ) : ℝ) * 3 ^ m)
    {f : PDE.Vec d → ℝ} (hf : Measurable f) :
    avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ℓ) f ^ (2 * (d : ℝ)) ≤
      ENNReal.ofReal (((3 : ℝ) ^ m / ℓ) ^ d) *
        ∑ j : Fin d → Fin (2 * q + 1),
          avgLpNorm (2 * d : ℕ) (cube (latticePoint (tileCenter z m q j)) (3 ^ m)) f ^
            (2 * (d : ℝ)) := by
  let N : ℕ := 2 * q + 1
  let S : ℝ := 3 ^ m
  have hS : 0 < S := by dsimp [S]; positivity
  let U := cube (latticePoint z) ℓ
  let Q (j : Fin d → Fin N) := cube (latticePoint (tileCenter z m q j)) S
  let g (x : PDE.Vec d) := ‖f x‖ₑ ^ (2 * (d : ℝ))
  change avgLpNorm (2 * d : ℕ) U f ^ _ ≤ ENNReal.ofReal ((S / ℓ) ^ d) *
    ∑ j, avgLpNorm (2 * d : ℕ) (Q j) f ^ _
  simp_rw [mom8_avgLpNorm_pow hd _ hf.aestronglyMeasurable.restrict]
  change (volume U)⁻¹ * (∫⁻ x in U, g x) ≤
    ENNReal.ofReal ((S / ℓ) ^ d) * ∑ j, (volume (Q j))⁻¹ * ∫⁻ x in Q j, g x
  have hvol (j : Fin d → Fin N) : volume (Q j) = ENNReal.ofReal S ^ d := volume_cube _ _
  have hvolU : volume U = ENNReal.ofReal ℓ ^ d := volume_cube _ _
  have hfin : ENNReal.ofReal S ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hSpos : ENNReal.ofReal S ^ d ≠ 0 :=
    (ENNReal.pow_pos (ENNReal.ofReal_pos.2 hS) _).ne'
  have hcoef : ENNReal.ofReal ((S / ℓ) ^ d) * (ENNReal.ofReal S ^ d)⁻¹ =
      (ENNReal.ofReal ℓ ^ d)⁻¹ := by
    have hℓ' : ENNReal.ofReal ℓ ^ d ≠ 0 := (ENNReal.pow_pos (ENNReal.ofReal_pos.2 hℓ) _).ne'
    have hℓ'' : ENNReal.ofReal ℓ ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    rw [div_pow, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hS.le,
      ENNReal.ofReal_pow hℓ.le, div_eq_mul_inv, mul_assoc, mul_left_comm,
      ENNReal.mul_inv_cancel hSpos hfin, mul_one]
  have hcover : (∫⁻ x in U, g x) ≤ ∫⁻ x in ⋃ j, Q j, g x := by
    have hsub : cube (latticePoint z) ℓ ⊆ cube (latticePoint z) (((2 * q + 1 : ℕ) : ℝ) * 3 ^ m) :=
      cube_subset_cube _ hℓq
    refine le_trans (lintegral_mono_set hsub) ?_
    exact lintegral_mono' (Measure.restrict_mono_ae (cube_ae_le_tiles z m q)) le_rfl
  have hsum := lintegral_iUnion_le (μ := volume) Q g
  rw [tsum_fintype] at hsum
  have hmain := hcover.trans hsum
  simp_rw [hvol]
  rw [hvolU, ← Finset.mul_sum, ← mul_assoc, hcoef]
  exact mul_le_mul_of_nonneg_left hmain bot_le

end IsotropicDrift.Moments8

end
