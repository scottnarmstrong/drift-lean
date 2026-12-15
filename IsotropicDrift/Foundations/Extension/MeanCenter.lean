/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.CubeAverages
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Changing the reference average

Section 4 of an earlier version. Averaging is bounded on a finite
observation set. Replacing the root average by the component average
costs at most a factor of two in the component norm.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {S V : Set (Vec d)}

/-- The difference between an average and a constant, as a constant function
on a finite target, is controlled by the (L^p) error on the averaging set. -/
theorem eLpNorm_const_sub_average_le {u : Vec d → ℝ} (a : ℝ)
    {p : ℝ} (hp : 1 ≤ p)
    (hS₀ : 0 < volume S) (hSt : volume S ≠ ⊤) (hV₀ : 0 < volume V)
    (hu : IntegrableOn u S) :
    eLpNorm (fun _ : Vec d => integralAverage S u - a) (ENNReal.ofReal p) (volumeOn V) ≤
      ((volume V) ^ (1 / p) * (volume S) ^ (-(1 / p))) *
        eLpNorm (fun y => u y - a) (ENNReal.ofReal p) (volumeOn S) := by
  let s := volume S
  let v := volume V
  have hq₀ : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hvolV : volumeOn V ≠ 0 := by
    intro he
    have h := congrArg (fun μ : Measure (Vec d) => μ univ) he
    rw [volumeOn, Measure.restrict_apply_univ] at h
    exact hV₀.ne' (by simpa using h)
  have hpos : 0 < s.toReal := ENNReal.toReal_pos hS₀.ne' hSt
  have h := abs_average_sub_le hpos hu a
  have hi : IntegrableOn (fun x => u x - a) S :=
    hu.sub (integrableOn_const (C := a) hSt)
  have hL := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal p)
    (ENNReal.one_le_ofReal.mpr hp) hi.aestronglyMeasurable
  rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal (zero_le_one.trans hp),
    Measure.restrict_apply_univ] at hL
  have ha := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal hSt,
    ofReal_integral_abs_eq_eLpNorm_one hi, ← Real.enorm_eq_ofReal_abs] at ha
  rw [eLpNorm_const _ hq₀ hvolV, ENNReal.toReal_ofReal (zero_le_one.trans hp),
    Measure.restrict_apply_univ]
  refine (mul_le_mul_left (ha.trans (mul_le_mul_right hL _)) _).trans_eq ?_
  have he : s⁻¹ * s ^ (1 - 1 / p) = s ^ (-(1 / p)) := by
    rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hS₀.ne' hSt]
    congr 1
    ring
  have hform : (s⁻¹ * (eLpNorm (fun x => u x - a) (ENNReal.ofReal p) (volumeOn S) *
      s ^ (1 - 1 / p))) * v ^ (1 / p) =
      (v ^ (1 / p) * (s⁻¹ * s ^ (1 - 1 / p))) *
        eLpNorm (fun x => u x - a) (ENNReal.ofReal p) (volumeOn S) := by ac_rfl
  rw [hform, he]

/-- Centering at the component average costs at most twice the norm of
centering at any other scalar. -/
theorem eLpNorm_sub_average_le_two {u : Vec d → ℝ} (a : ℝ)
    {p : ℝ} (hp : 1 ≤ p) (hV₀ : 0 < volume V) (hVt : volume V ≠ ⊤)
    (hu : IntegrableOn u V) :
    eLpNorm (fun x => u x - integralAverage V u) (ENNReal.ofReal p) (volumeOn V) ≤
      2 * eLpNorm (fun x => u x - a) (ENNReal.ofReal p) (volumeOn V) := by
  have h := eLpNorm_const_sub_average_le a hp hV₀ hVt hV₀ hu
  rw [← ENNReal.rpow_add _ _ hV₀.ne' hVt, add_neg_cancel, ENNReal.rpow_zero, one_mul] at h
  have he : (fun x => u x - integralAverage V u) =
      (fun x => u x - a) + (fun _ => -(integralAverage V u - a)) := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [he]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  rw [show (fun _ : Vec d => -(integralAverage V u - a)) =
    -(fun _ : Vec d => integralAverage V u - a) from rfl, eLpNorm_neg, two_mul]
  exact add_le_add le_rfl h

end IsotropicDrift.Foundations.Extension
