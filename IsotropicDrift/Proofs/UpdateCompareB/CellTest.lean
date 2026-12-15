/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Proofs.Cover.Residual
import IsotropicDrift.Proofs.UpdateStep7.Pass
import IsotropicDrift.Proofs.UpdateStep7.Cover
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The cell test from the incoming bound on cubes (Section 11)

`e.upd.incoming` bounds `s ‖f_ν‖_{L̲^{2d}(Q)} ≤ d_ν` on the cubes `Q` of side `s = s_ν`.  The ball
`B_{3s}(x_W)` lies in the cube `x_W + 7 s □₀`, which is tiled, up to a null set, by `7^d` cubes of
side `s` when `x_W ∈ ℤ^d` and `s = 3^l`.  The normalized `L^{2d}` norm on the union of the tiles
is at most the largest norm on a tile, and a ball of radius `3s` contains a cube of side `6s/√d`.
This gives `s ‖f_ν‖_{L̲^{2d}(B_{3s}(x_W))} ≤ (7√d/6)^{1/2} d_ν ≤ 7^d d_ν`, the cell test with the
constant `C_0 = 7^d` of `IsCellMass`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompareB

variable {d : ℕ}

/-- The real inequality behind the constant `7^d`. -/
theorem cmpb_cell_const (hd : 0 < d) {s D : ℝ} (hs : 0 < s) (hD : 0 ≤ D) :
    s * (Real.sqrt (2 * (3 * s) / Real.sqrt d))⁻¹ * (Real.sqrt (7 * s) * (D / s)) ≤ 7 ^ d * D := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set r := Real.sqrt d with hr
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.mpr hd1
  have hr0 : 0 < r := by linarith only [hr1]
  have hrd : r ≤ d := by
    have : r * r = d := Real.mul_self_sqrt (by linarith only [hd1])
    nlinarith only [this, hr1]
  have ha : 0 < 2 * (3 * s) / r := by positivity
  have h7 : 0 < 7 * s := by positivity
  set t := Real.sqrt (7 * s) / Real.sqrt (2 * (3 * s) / r) with ht
  have ht2 : t ^ 2 = 7 * r / 6 := by
    rw [ht, div_pow, Real.sq_sqrt h7.le, Real.sq_sqrt ha.le]
    field_simp
    ring
  have hd7 : (d : ℝ) ≤ 7 ^ d := by
    have := (Nat.lt_pow_self (by norm_num : 1 < 7) (n := d)).le
    exact_mod_cast this
  have h7d : (7 : ℝ) ≤ 7 ^ d := by
    calc (7 : ℝ) = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have ht7 : t ≤ 7 ^ d := by
    have h1 : t ^ 2 ≤ ((7 : ℝ) ^ d) ^ 2 := by
      rw [ht2]
      have h2 : 7 * r / 6 ≤ 7 * d := by linarith only [hrd]
      have h3 : (7 : ℝ) * d ≤ (7 ^ d) * (7 ^ d) := mul_le_mul h7d hd7 (by positivity) (by positivity)
      nlinarith only [h2, h3]
    exact le_of_sq_le_sq h1 (by positivity)
  have e : s * (Real.sqrt (2 * (3 * s) / r))⁻¹ * (Real.sqrt (7 * s) * (D / s)) = t * D := by
    rw [ht]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right ht7 hD

/-- **The cell test from the tiles** (Section 11): for `x_W = xi ∈ ℤ^d` and `s = 3^l`, if
`s ‖f‖_{L̲^{2d}(Q)} ≤ D` on the `7^d` tiles `Q` of side `s` of the cube `x_W + 7 s □₀`, then
`s ‖f‖_{L̲^{2d}(B_{3s}(x_W))} ≤ 7^d D`. -/
theorem cmpb_cell_test_of_tiles (hd : 0 < d) (xi : Fin d → ℤ) (l : ℕ) {f : Vec d → Vec d}
    {D : ℝ} (hD : 0 ≤ D)
    (hf : VecMemLp (2 * d : ℕ) (cube (latticePoint xi) (7 * (3 : ℝ) ^ l)) f)
    (htile : ∀ j : Fin d → Fin (2 * 3 + 1),
      ENNReal.ofReal ((3 : ℝ) ^ l) *
          vecAvgLpNorm (2 * d : ℕ) (cube (latticePoint (DriftLimit.tileCenter xi l 3 j)) ((3 : ℝ) ^ l)) f ≤
        ENNReal.ofReal D) :
    ENNReal.ofReal ((3 : ℝ) ^ l) *
        vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint xi) (3 * (3 : ℝ) ^ l)) f ≤
      ENNReal.ofReal (7 ^ d * D) := by
  set s : ℝ := (3 : ℝ) ^ l with hs
  have hs0 : 0 < s := by positivity
  set c := latticePoint xi with hc
  set g : Vec d → ℝ := fun x => vecEuclideanNorm (f x) with hg
  have h7 : (((2 * 3 + 1 : ℕ) : ℝ)) * s = 7 * s := by norm_num
  have hgm : AEStronglyMeasurable g (volume.restrict (cube c (((2 * 3 + 1 : ℕ) : ℝ) * 3 ^ l))) := by
    rw [h7]
    exact continuous_vecEuclideanNorm.comp_aestronglyMeasurable
      (AEMeasurable.of_eval fun j => (hf j).aemeasurable).aestronglyMeasurable
  -- the normalized norm on the big cube
  have hbig : avgLpNorm (2 * d : ℕ) (cube c (((2 * 3 + 1 : ℕ) : ℝ) * 3 ^ l)) g ≤
      ENNReal.ofReal (D / s) := by
    refine Cover.avgLpNorm_le_of_tiles hd xi l 3 hgm fun j => ?_
    have h := htile j
    rw [ENNReal.ofReal_div_of_pos hs0, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hs0).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h
  rw [h7] at hbig
  -- the ball and the cube
  have hball : eBall c (3 * s) ⊆ cube c (7 * s) := by
    intro x hx i _
    have h1 : |x i - c i| ≤ vecEuclideanNorm (x - c) :=
      (norm_le_pi_norm (x - c) i).trans (norm_le_vecEuclideanNorm (x - c))
    have h2 : vecEuclideanNorm (x - c) < 3 * s := hx
    have h3 := abs_lt.mp (h1.trans_lt h2)
    constructor <;> linarith only [h3.1, h3.2, hs0]
  have hBfin : volume (eBall c (3 * s)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube c (7 * s)).isBoundedDomain.isBounded.measure_lt_top.ne (measure_mono hball)
  have hvol := UpdateStep7.volume_ge_of_ball hd (c := c) (by positivity : 0 < 3 * s)
    (D := eBall c (3 * s)) subset_rfl
  have hav := UpdateStep7.avgLpNorm_le_of_cube_le hd (c := c) (a := 2 * (3 * s) / Real.sqrt d)
    (by positivity [Real.sqrt_pos.mpr (by exact_mod_cast hd : (0 : ℝ) < d)]) hvol hBfin g
  have hmono : eLpNorm g (2 * d : ℕ) (volume.restrict (eBall c (3 * s))) ≤
      eLpNorm g (2 * d : ℕ) (volume.restrict (cube c (7 * s))) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hball le_rfl)
  rw [UpdateStep7.eLpNorm_cube_eq hd c (by positivity : 0 < 7 * s)] at hmono
  have hmain : avgLpNorm (2 * d : ℕ) (eBall c (3 * s)) g ≤
      ENNReal.ofReal (Real.sqrt (2 * (3 * s) / Real.sqrt d))⁻¹ *
        (ENNReal.ofReal (Real.sqrt (7 * s)) * ENNReal.ofReal (D / s)) :=
    hav.trans (mul_le_mul_right (hmono.trans (mul_le_mul_right hbig _)) _)
  change ENNReal.ofReal s * avgLpNorm (2 * d : ℕ) (eBall c (3 * s)) g ≤ _
  refine (mul_le_mul_right hmain _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← ENNReal.ofReal_mul hs0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have := cmpb_cell_const hd hs0 hD
  rw [← mul_assoc]
  exact this

end IsotropicDrift.UpdateCompareB

end
