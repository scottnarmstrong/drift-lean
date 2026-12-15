/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomGram.Basic
import Mathlib.Tactic.LinearCombination

/-! # First-order bounds for the Euclidean distance

The radial direction `ν_a(y) = (y - a) / |y - a|` and the estimates (e.lin) of
Section 7: for `|e| < |y - a|`,
`0 ≤ |y + e - a| - |y - a| - e ⬝ ν_a(y) ≤ |e| ^ 2 / (2 (|y - a| - |e|))` and
`|ν_a(y + e) - ν_a(y)| ≤ 2 |e| / |y - a|`. All norms are Euclidean.
-/

public section

open PDE

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- The radial direction `ν_a(y) = (y - a) / |y - a|` (zero when `y = a`). -/
@[expose] noncomputable def radialDir (a y : Vec d) : Vec d :=
  (vecEuclideanNorm (y - a))⁻¹ • (y - a)

/-- The radial direction has length at most one. -/
theorem vecEuclideanNorm_radialDir_le_one (a y : Vec d) :
    vecEuclideanNorm (radialDir a y) ≤ 1 := by
  rw [radialDir, vecEuclideanNorm_smul, abs_of_nonneg
    (inv_nonneg.mpr (vecEuclideanNorm_nonneg _))]
  exact inv_mul_le_one

/-- Away from the center the radial direction is a unit vector. -/
theorem vecEuclideanNorm_radialDir {a y : Vec d} (h : y ≠ a) :
    vecEuclideanNorm (radialDir a y) = 1 := by
  have hr : vecEuclideanNorm (y - a) ≠ 0 := fun h0 =>
    h (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp h0))
  rw [radialDir, vecEuclideanNorm_smul, abs_of_nonneg
    (inv_nonneg.mpr (vecEuclideanNorm_nonneg _))]
  exact inv_mul_cancel₀ hr

/-- `|y - a| ν_a(y) = y - a`, also at the center. -/
theorem vecEuclideanNorm_smul_radialDir (a y : Vec d) :
    vecEuclideanNorm (y - a) • radialDir a y = y - a := by
  by_cases h : vecEuclideanNorm (y - a) = 0
  · rw [h, zero_smul, vecEuclideanNorm_eq_zero_iff.mp h]
  · rw [radialDir, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- `|y - a| (e ⬝ ν_a(y)) = e ⬝ (y - a)`. -/
theorem vecEuclideanNorm_mul_vecDot_radialDir (a y e : Vec d) :
    vecEuclideanNorm (y - a) * vecDot e (radialDir a y) = vecDot e (y - a) := by
  conv_rhs => rw [← vecEuclideanNorm_smul_radialDir a y]
  simp only [vecDot_eq_dotProduct, dotProduct_smul, smul_eq_mul]

private theorem abs_vecDot_radialDir_le (a y e : Vec d) :
    |vecDot e (radialDir a y)| ≤ vecEuclideanNorm e := by
  refine (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans ?_
  exact mul_le_of_le_one_right (vecEuclideanNorm_nonneg e)
    (vecEuclideanNorm_radialDir_le_one a y)

/-- Expansion of `|y + e - a| ^ 2` around `y`. -/
theorem vecEuclideanNorm_add_sub_center_sq (a y e : Vec d) :
    vecEuclideanNorm (y + e - a) ^ 2 =
      vecEuclideanNorm (y - a) ^ 2 +
        2 * (vecEuclideanNorm (y - a) * vecDot e (radialDir a y)) + vecEuclideanNorm e ^ 2 := by
  rw [vecEuclideanNorm_mul_vecDot_radialDir, add_sub_right_comm, vecEuclideanNorm_add_sq,
    vecDot_comm]

/-- Lower first-order bound (convexity of the distance), valid for all `a`, `y`, `e`:
`0 ≤ |y + e - a| - |y - a| - e ⬝ ν_a(y)`. -/
theorem zero_le_norm_add_sub_sub_vecDot (a y e : Vec d) :
    0 ≤ vecEuclideanNorm (y + e - a) - vecEuclideanNorm (y - a) -
      vecDot e (radialDir a y) := by
  set r := vecEuclideanNorm (y - a) with hr
  set t := vecDot e (radialDir a y) with ht
  have hsq : (r + t) ^ 2 ≤ vecEuclideanNorm (y + e - a) ^ 2 := by
    have hte : t ^ 2 ≤ vecEuclideanNorm e ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (vecEuclideanNorm_nonneg e)]
      exact abs_vecDot_radialDir_le a y e
    rw [vecEuclideanNorm_add_sub_center_sq, ← hr, ← ht]
    linarith only [hte]
  have h := abs_le_of_sq_le_sq hsq (vecEuclideanNorm_nonneg _)
  linarith only [le_abs_self (r + t), h]

/-- Upper first-order bound: if `|e| < |y - a|`, then
`|y + e - a| - |y - a| - e ⬝ ν_a(y) ≤ |e| ^ 2 / (2 (|y - a| - |e|))`. -/
theorem norm_add_sub_sub_vecDot_le {a y e : Vec d}
    (h : vecEuclideanNorm e < vecEuclideanNorm (y - a)) :
    vecEuclideanNorm (y + e - a) - vecEuclideanNorm (y - a) - vecDot e (radialDir a y) ≤
      vecEuclideanNorm e ^ 2 /
        (2 * (vecEuclideanNorm (y - a) - vecEuclideanNorm e)) := by
  have hlow := zero_le_norm_add_sub_sub_vecDot a y e
  have hsq := vecEuclideanNorm_add_sub_center_sq a y e
  have ht := (abs_le.mp (abs_vecDot_radialDir_le a y e)).1
  set r := vecEuclideanNorm (y - a)
  set s := vecEuclideanNorm (y + e - a)
  set t := vecDot e (radialDir a y)
  set q := vecEuclideanNorm e
  rw [le_div_iff₀ (mul_pos two_pos (sub_pos.mpr h))]
  have hden : 2 * (r - q) ≤ s + (r + t) := by linarith only [hlow, ht]
  have hprod : (s - r - t) * (s + (r + t)) = q ^ 2 - t ^ 2 := by
    linear_combination hsq
  calc
    _ ≤ (s - r - t) * (s + (r + t)) := mul_le_mul_of_nonneg_left hden hlow
    _ ≤ q ^ 2 := by
      rw [hprod]
      exact sub_le_self _ (sq_nonneg t)

/-- The first estimate of (e.lin) (Section 7): for `|e| < |y - a|`,
`0 ≤ |y + e - a| - |y - a| - e ⬝ ν_a(y) ≤ |e| ^ 2 / (2 (|y - a| - |e|))`. -/
theorem norm_add_sub_le (a y e : Vec d)
    (h : vecEuclideanNorm e < vecEuclideanNorm (y - a)) :
    0 ≤ vecEuclideanNorm (y + e - a) - vecEuclideanNorm (y - a) -
        vecDot e (radialDir a y) ∧
      vecEuclideanNorm (y + e - a) - vecEuclideanNorm (y - a) - vecDot e (radialDir a y) ≤
        vecEuclideanNorm e ^ 2 /
          (2 * (vecEuclideanNorm (y - a) - vecEuclideanNorm e)) :=
  ⟨zero_le_norm_add_sub_sub_vecDot a y e, norm_add_sub_sub_vecDot_le h⟩

/-- The second estimate of (e.lin) (Section 7): `|ν_a(y + e) - ν_a(y)| ≤ 2 |e| / |y - a|`.
Only `y ≠ a` is needed; in particular it holds when `|e| < |y - a|`. -/
theorem vecEuclideanNorm_radialDir_add_sub_le {a y : Vec d} (hy : y ≠ a) (e : Vec d) :
    vecEuclideanNorm (radialDir a (y + e) - radialDir a y) ≤
      2 * vecEuclideanNorm e / vecEuclideanNorm (y - a) := by
  set r := vecEuclideanNorm (y - a) with hr
  set s := vecEuclideanNorm (y + e - a) with hs
  have hr0 : 0 < r := lt_of_le_of_ne (vecEuclideanNorm_nonneg _) fun h =>
    hy (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp h.symm))
  have hsplit : radialDir a (y + e) - radialDir a y =
      ((r - s) / r) • radialDir a (y + e) + r⁻¹ • e := by
    have h1 : s • radialDir a (y + e) = y + e - a := vecEuclideanNorm_smul_radialDir a (y + e)
    have h2 : radialDir a y = r⁻¹ • (y - a) := rfl
    have h3 : (r - s) / r = 1 - r⁻¹ * s := by
      rw [sub_div, div_self hr0.ne', div_eq_inv_mul]
    have h4 : y + e - a = (y - a) + e := add_sub_right_comm y e a
    rw [h3, sub_smul, one_smul, mul_smul, h1, h2, h4, smul_add]
    abel
  have hrs : |r - s| ≤ vecEuclideanNorm e := by
    have h1 := vecEuclideanNorm_add_le (y - a) e
    have h2 := vecEuclideanNorm_add_le (y + e - a) (-e)
    rw [show y - a + e = y + e - a from (add_sub_right_comm y e a).symm, ← hr, ← hs] at h1
    rw [show y + e - a + -e = y - a by abel, vecEuclideanNorm_neg, ← hr, ← hs] at h2
    exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
  rw [hsplit]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_div, abs_of_pos hr0,
    abs_of_pos (inv_pos.mpr hr0)]
  have hfirst : |r - s| / r * vecEuclideanNorm (radialDir a (y + e)) ≤
      vecEuclideanNorm e / r :=
    (mul_le_of_le_one_right (by positivity) (vecEuclideanNorm_radialDir_le_one _ _)).trans
      (div_le_div_of_nonneg_right hrs hr0.le)
  have hsecond : r⁻¹ * vecEuclideanNorm e = vecEuclideanNorm e / r := inv_mul_eq_div _ _
  rw [hsecond, two_mul, add_div]
  exact add_le_add hfirst le_rfl

/-- If `y ≠ a` and `y + e` lies outside the open ball of radius `H ≥ 0` about `a`, then
`e ⬝ ν_a(y) ≥ (H - |y - a|) - |e| ^ 2 / (2 |y - a|)`
(Section 7, proof of Proposition p.enlargement, Step 4, "expanding `|q - a| ^ 2 ≥ H ^ 2`"). -/
theorem sub_sq_div_le_vecDot_radialDir {a y e : Vec d} (hy : y ≠ a) {H : ℝ} (hH : 0 ≤ H)
    (h : H ≤ vecEuclideanNorm (y + e - a)) :
    H - vecEuclideanNorm (y - a) -
        vecEuclideanNorm e ^ 2 / (2 * vecEuclideanNorm (y - a)) ≤
      vecDot e (radialDir a y) := by
  have hsq := vecEuclideanNorm_add_sub_center_sq a y e
  have hH2 := pow_le_pow_left₀ hH h 2
  have hr0 : 0 < vecEuclideanNorm (y - a) :=
    lt_of_le_of_ne (vecEuclideanNorm_nonneg _) fun h =>
      hy (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp h.symm))
  set r := vecEuclideanNorm (y - a)
  set t := vecDot e (radialDir a y)
  set q := vecEuclideanNorm e
  rw [sub_le_comm, le_div_iff₀ (mul_pos two_pos hr0)]
  have hs := sq_nonneg (H - r)
  linear_combination hsq + hH2 + hs

end IsotropicDrift.Foundations
