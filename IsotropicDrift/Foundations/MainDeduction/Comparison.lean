/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import IsotropicDrift.Construction.EndgameDefs
import IsotropicDrift.Foundations.Params.Exponents
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The triangle-inequality step of Section 5, at the rate from
Section 1. -/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.MainDeduction

open PDE Construction

variable {d : ℕ}

/-- The rate in e.main.rate is at most τ/4 over the printed parameter range
(Section 5). -/
theorem mainRate_le_quarter {K : DimensionalConstants d} {α p s : ℝ}
    (hα : 1 < α) (hs : s ≤ 1) :
    mainRate d (K.tau α) p s ≤ K.tau α / 4 := by
  have ht := K.tau_pos hα
  have ht' := K.tau_bounds (α := α) |>.1
  apply (min_le_left _ _).trans
  have h₁ := mul_le_mul_of_nonneg_right hs (sq_nonneg (K.tau α))
  have h₂ := mul_le_mul_of_nonneg_right ht' ht.le
  rw [← pow_two] at h₂
  linarith only [h₁, h₂, ht]

private theorem triangle_avg {U : Set (Vec d)} (u v w : H1Function U) :
    avgLpNorm 2 U (fun x => u.toFun x - w.toFun x) ≤
      avgLpNorm 2 U (fun x => u.toFun x - v.toFun x) +
        avgLpNorm 2 U (fun x => v.toFun x - w.toFun x) := by
  let μ := (volume U)⁻¹ • volume.restrict U
  have h := eLpNorm_add_le (μ := μ) (p := 2) (f := fun x => u.toFun x - v.toFun x)
    (g := fun x => v.toFun x - w.toFun x) one_le_two
  have he : (fun x => u.toFun x - v.toFun x) + (fun x => v.toFun x - w.toFun x) =
      (fun x => u.toFun x - w.toFun x) := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [he] at h
  exact h

/-- The homogeneous triangle inequality absorbs the correction (Section 5).
The nonnegative quantity B is the trace term plus the source regularity term
in either of the two clauses of Section 4. -/
theorem comparison_add_correction {m : ℕ} {τ γ C D : ℝ} (hγ : γ ≤ τ / 4)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (u w uhom : H1Function (triadicCube d m)) (f : Vec d → ℝ) (B : ℝ≥0∞)
    (hcomp : ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
      avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - w.toFun x) ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (-(γ * m))) *
        (B + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 (triadicCube d m) f))
    (hcorr : avgLpNorm 2 (triadicCube d m) (fun x => w.toFun x - uhom.toFun x) ≤
      ENNReal.ofReal (D * (3 : ℝ) ^ ((2 - τ / 4) * m)) * avgLpNorm 2 (triadicCube d m) f) :
    ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
      avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
      ENNReal.ofReal ((C + D) * (3 : ℝ) ^ (-(γ * m))) *
        (B + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 (triadicCube d m) f) := by
  let R : ℝ := 3 ^ m
  let U := triadicCube d m
  let F := avgLpNorm 2 U f
  let Y := B + ENNReal.ofReal R * F
  let q : ℝ := (3 : ℝ) ^ (-(γ * m))
  have hpow : R⁻¹ * (D * (3 : ℝ) ^ ((2 - τ / 4) * m)) ≤ (D * q) * R := by
    have he : R⁻¹ * (D * (3 : ℝ) ^ ((2 - τ / 4) * m)) =
        D * (3 : ℝ) ^ ((1 - τ / 4) * m) := by
      dsimp only [R]
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), mul_left_comm,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 2
      ring
    rw [he, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hD
    dsimp only [R, q]
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hh := mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hh]
  have hsmall : ENNReal.ofReal R⁻¹ *
      avgLpNorm 2 U (fun x => w.toFun x - uhom.toFun x) ≤ ENNReal.ofReal (D * q) * Y := by
    calc
      _ ≤ ENNReal.ofReal R⁻¹ * (ENNReal.ofReal (D * (3 : ℝ) ^ ((2 - τ / 4) * m)) * F) :=
        mul_le_mul_right hcorr _
      _ ≤ ENNReal.ofReal (D * q) * (ENNReal.ofReal R * F) := by
        have hp : 0 ≤ D * q := mul_nonneg hD (Real.rpow_nonneg (by norm_num) _)
        calc
          _ = ENNReal.ofReal (R⁻¹ * (D * (3 : ℝ) ^ ((2 - τ / 4) * m))) * F := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ R⁻¹)]
          _ ≤ ENNReal.ofReal (D * q * R) * F := mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) _
          _ = _ := by rw [ENNReal.ofReal_mul hp, mul_assoc]
      _ ≤ _ := mul_le_mul_right le_add_self _
  calc
    _ ≤ ENNReal.ofReal R⁻¹ * (avgLpNorm 2 U (fun x => u.toFun x - w.toFun x) +
        avgLpNorm 2 U (fun x => w.toFun x - uhom.toFun x)) :=
      mul_le_mul_right (triangle_avg u w uhom) _
    _ ≤ ENNReal.ofReal (C * q) * Y + ENNReal.ofReal (D * q) * Y := by
      rw [mul_add]
      exact add_le_add hcomp hsmall
    _ = _ := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

end IsotropicDrift.MainDeduction

end
