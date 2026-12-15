/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The real arithmetic at the end of the harmonic approximation

The energy bound, written with the powers of the scale, is bounded by a constant times
`(κ + ω^{min{1/4,1/d}}) N`.
-/

public section

namespace IsotropicDrift.Construction

private theorem rpow_le_min {ω m y : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hy : 0 ≤ m)
    (hmy : m ≤ y) : ω ^ y ≤ ω ^ m :=
  Real.rpow_le_rpow_of_exponent_ge' hω0 hω1 hy hmy

theorem harmonic_final_arith {d : ℕ} (hd : 3 ≤ d) {Cen cM E3 ρ16 ρ145 Cx ρ4 Λ N kap ω s S M Vm Pn
    ε : ℝ} (hCen : 0 ≤ Cen) (hcM : 0 ≤ cM) (hE3 : 0 ≤ E3) (hρ16 : 0 < ρ16)
    (hρ145 : 0 < ρ145) (hCx : 0 ≤ Cx) (hρ4 : 0 < ρ4) (hΛ : 0 < Λ) (hN : 0 ≤ N)
    (hkap : 0 ≤ kap) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hM : M = cM * N) (hVm : Vm ≤ Real.sqrt ω * (ρ16 * Λ)) (hPn0 : 0 ≤ Pn)
    (hPn : Pn ≤ Cx * (N * ρ4 * Λ))
    (hε : ε / s = E3 * (kap + ω ^ (1 / (d : ℝ))) * (N * Λ))
    (hS : S ≤ Cen * (kap * M * (ρ16 * Λ) + M * Vm + ε / s +
      Real.sqrt (M * Vm * Pn))) :
    S / (ρ145 * Λ) ≤ Cen * (cM * ρ16 + E3 + Real.sqrt (cM * ρ16 * Cx * ρ4)) / ρ145 *
      (kap + ω ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) * N := by
  subst hM
  set m := min (1 / 4 : ℝ) (1 / (d : ℝ)) with hm
  have hm0 : 0 ≤ m := le_min (by norm_num) (by positivity)
  have hm4 : m ≤ 1 / 4 := min_le_left _ _
  have hmd : m ≤ 1 / (d : ℝ) := min_le_right _ _
  have hωm : 0 ≤ ω ^ m := Real.rpow_nonneg hω0 _
  have h1 : ω ^ (1 / (d : ℝ)) ≤ ω ^ m := rpow_le_min hω0 hω1 hm0 hmd
  have h2 : Real.sqrt ω ≤ ω ^ m := by
    rw [Real.sqrt_eq_rpow]; exact rpow_le_min hω0 hω1 hm0 (hm4.trans (by norm_num))
  have h3 : Real.sqrt (Real.sqrt ω) ≤ ω ^ m := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hω0]
    exact rpow_le_min hω0 hω1 hm0 (by norm_num; exact hm4)
  -- the square-root term
  have h4 : Real.sqrt (cM * N * Vm * Pn) ≤
      Real.sqrt (cM * ρ16 * Cx * ρ4) * ω ^ m * (N * Λ) := by
    have hb : cM * N * Vm * Pn ≤ (cM * ρ16 * Cx * ρ4 * (N * Λ) ^ 2) * Real.sqrt ω := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hVm (mul_nonneg hcM hN)) hPn hPn0
        (by positivity)
      calc cM * N * Vm * Pn ≤ cM * N * (Real.sqrt ω * (ρ16 * Λ)) * (Cx * (N * ρ4 * Λ)) := this
        _ = _ := by ring
    refine (Real.sqrt_le_sqrt hb).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    have : 0 ≤ Real.sqrt (cM * ρ16 * Cx * ρ4) * (N * Λ) := by positivity
    calc _ = Real.sqrt (cM * ρ16 * Cx * ρ4) * (N * Λ) * Real.sqrt (Real.sqrt ω) := by ring
      _ ≤ Real.sqrt (cM * ρ16 * Cx * ρ4) * (N * Λ) * ω ^ m :=
          mul_le_mul_of_nonneg_left h3 this
      _ = _ := by ring
  have hcw : 0 ≤ Real.sqrt (cM * ρ16 * Cx * ρ4) := Real.sqrt_nonneg _
  have h5 : kap * (cM * N) * (ρ16 * Λ) + cM * N * Vm + ε / s +
      Real.sqrt (cM * N * Vm * Pn) ≤
      ((cM * ρ16 + E3 + Real.sqrt (cM * ρ16 * Cx * ρ4)) * (kap + ω ^ m)) * (N * Λ) := by
    rw [hε]
    have e1 : cM * N * Vm ≤ cM * N * (ω ^ m * (ρ16 * Λ)) := by
      exact mul_le_mul_of_nonneg_left (hVm.trans (mul_le_mul_of_nonneg_right h2
        (by positivity))) (mul_nonneg hcM hN)
    have e2 : E3 * (kap + ω ^ (1 / (d : ℝ))) * (N * Λ) ≤ E3 * (kap + ω ^ m) * (N * Λ) := by
      gcongr
    nlinarith only [e1, e2, h4, mul_nonneg (mul_nonneg hcw hkap) (mul_nonneg hN hΛ.le)]
  have h6 : S ≤ Cen * (((cM * ρ16 + E3 + Real.sqrt (cM * ρ16 * Cx * ρ4)) * (kap + ω ^ m)) *
      (N * Λ)) := hS.trans (mul_le_mul_of_nonneg_left h5 hCen)
  rw [div_le_iff₀ (by positivity)]
  calc S ≤ _ := h6
    _ = _ := by field_simp

end IsotropicDrift.Construction

end
