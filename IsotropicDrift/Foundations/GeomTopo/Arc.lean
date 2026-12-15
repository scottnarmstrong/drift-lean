/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Unit-speed great-circle arcs (Section 7)

"Follow the great circle of `Σ_J` from `p` at unit speed with initial velocity `-e/|e|`. For
arclength at most `3.1 R` the velocity stays within `5√d g` of `-e/|e|`."

For orthonormal `u`, `w` (Euclidean) and `ρ > 0`, `greatCircle c u w ρ` is the unit-speed
parametrisation `t ↦ c + ρ (cos (t/ρ) u + sin (t/ρ) w)` of the great circle of radius `ρ` about `c`
in the plane `c + span{u, w}`, starting at `c + ρ u` with initial velocity `w`.

* it stays on the sphere (`vecEuclideanNorm_greatCircle_sub`),
* it has unit velocity `greatCircleVel` (`hasDerivAt_greatCircle`, `vecEuclideanNorm_greatCircleVel`),
* it is `1`-Lipschitz (`vecEuclideanNorm_greatCircle_sub_le`),
* its velocity turns slowly: `|v(t) - v(0)| ≤ |t|/ρ` (`vecEuclideanNorm_greatCircleVel_sub_le`).
-/

public section

open PDE

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- Unit-speed great circle of radius `ρ` about `c` in the plane `span{u, w}`, through `c + ρ u`
at `t = 0` with velocity `w`. -/
@[expose] noncomputable def greatCircle (c u w : Vec d) (ρ t : ℝ) : Vec d :=
  c + ρ • (Real.cos (t / ρ) • u + Real.sin (t / ρ) • w)

/-- The velocity of `greatCircle`. -/
@[expose] noncomputable def greatCircleVel (u w : Vec d) (ρ t : ℝ) : Vec d :=
  -Real.sin (t / ρ) • u + Real.cos (t / ρ) • w

theorem vecNormSq_comb {u w : Vec d} (hu : vecNormSq u = 1) (hw : vecNormSq w = 1)
    (huw : vecDot u w = 0) (a b : ℝ) : vecNormSq (a • u + b • w) = a ^ 2 + b ^ 2 := by
  rw [vecNormSq_add_expand, vecNormSq_smul, vecNormSq_smul, hu, hw]
  have : vecDot (a • u) (b • w) = a * b * vecDot u w := by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [this, huw]
  ring

variable {c u w : Vec d} {ρ : ℝ}

theorem vecEuclideanNorm_greatCircle_sub (hu : vecNormSq u = 1) (hw : vecNormSq w = 1)
    (huw : vecDot u w = 0) (hρ : 0 < ρ) (t : ℝ) :
    vecEuclideanNorm (greatCircle c u w ρ t - c) = ρ := by
  rw [greatCircle, add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_pos hρ]
  have h := vecNormSq_comb hu hw huw (Real.cos (t / ρ)) (Real.sin (t / ρ))
  rw [Real.cos_sq_add_sin_sq] at h
  have : vecEuclideanNorm (Real.cos (t / ρ) • u + Real.sin (t / ρ) • w) = 1 := by
    rw [vecEuclideanNorm, h, Real.sqrt_one]
  rw [this, mul_one]

theorem vecEuclideanNorm_greatCircleVel (hu : vecNormSq u = 1) (hw : vecNormSq w = 1)
    (huw : vecDot u w = 0) (ρ t : ℝ) : vecEuclideanNorm (greatCircleVel u w ρ t) = 1 := by
  have h := vecNormSq_comb hu hw huw (-Real.sin (t / ρ)) (Real.cos (t / ρ))
  have h2 : (-Real.sin (t / ρ)) ^ 2 + Real.cos (t / ρ) ^ 2 = 1 := by
    rw [neg_sq, add_comm, Real.cos_sq_add_sin_sq]
  rw [h2] at h
  rw [greatCircleVel, vecEuclideanNorm, h, Real.sqrt_one]

/-- `2 - 2 cos x ≤ x²`. -/
private theorem two_sub_two_cos_le (x : ℝ) : 2 - 2 * Real.cos x ≤ x ^ 2 := by
  have := Real.one_sub_sq_div_two_le_cos (x := x)
  linarith

theorem vecEuclideanNorm_greatCircle_sub_le (hu : vecNormSq u = 1) (hw : vecNormSq w = 1)
    (huw : vecDot u w = 0) (hρ : 0 < ρ) (t s : ℝ) :
    vecEuclideanNorm (greatCircle c u w ρ t - greatCircle c u w ρ s) ≤ |t - s| := by
  have e : greatCircle c u w ρ t - greatCircle c u w ρ s =
      ρ • ((Real.cos (t / ρ) - Real.cos (s / ρ)) • u +
        (Real.sin (t / ρ) - Real.sin (s / ρ)) • w) := by
    rw [greatCircle, greatCircle]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, vecEuclideanNorm_smul, abs_of_pos hρ]
  have h := vecNormSq_comb hu hw huw (Real.cos (t / ρ) - Real.cos (s / ρ))
    (Real.sin (t / ρ) - Real.sin (s / ρ))
  have h2 : (Real.cos (t / ρ) - Real.cos (s / ρ)) ^ 2 + (Real.sin (t / ρ) - Real.sin (s / ρ)) ^ 2
      = 2 - 2 * Real.cos (t / ρ - s / ρ) := by
    rw [Real.cos_sub]
    have := Real.cos_sq_add_sin_sq (t / ρ)
    have := Real.cos_sq_add_sin_sq (s / ρ)
    nlinarith
  rw [h2] at h
  have h3 := two_sub_two_cos_le (t / ρ - s / ρ)
  have hnn : 0 ≤ ρ * vecEuclideanNorm ((Real.cos (t / ρ) - Real.cos (s / ρ)) • u +
      (Real.sin (t / ρ) - Real.sin (s / ρ)) • w) := by
    have := vecEuclideanNorm_nonneg ((Real.cos (t / ρ) - Real.cos (s / ρ)) • u +
      (Real.sin (t / ρ) - Real.sin (s / ρ)) • w)
    positivity
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs, mul_pow, vecEuclideanNorm_sq, h]
  have : (t - s) ^ 2 = ρ ^ 2 * (t / ρ - s / ρ) ^ 2 := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left h3 (sq_nonneg ρ)

theorem vecEuclideanNorm_greatCircleVel_sub_le (hu : vecNormSq u = 1) (hw : vecNormSq w = 1)
    (huw : vecDot u w = 0) (hρ : 0 < ρ) (t : ℝ) :
    vecEuclideanNorm (greatCircleVel u w ρ t - greatCircleVel u w ρ 0) ≤ |t| / ρ := by
  have e : greatCircleVel u w ρ t - greatCircleVel u w ρ 0 =
      (-Real.sin (t / ρ)) • u + (Real.cos (t / ρ) - 1) • w := by
    rw [greatCircleVel, greatCircleVel]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_div, Real.sin_zero,
      Real.cos_zero]
    ring
  rw [e]
  have h := vecNormSq_comb hu hw huw (-Real.sin (t / ρ)) (Real.cos (t / ρ) - 1)
  have h2 : (-Real.sin (t / ρ)) ^ 2 + (Real.cos (t / ρ) - 1) ^ 2 = 2 - 2 * Real.cos (t / ρ) := by
    have := Real.cos_sq_add_sin_sq (t / ρ)
    nlinarith
  rw [h2] at h
  have h3 := two_sub_two_cos_le (t / ρ)
  apply le_of_sq_le_sq _ (by positivity)
  rw [vecEuclideanNorm_sq, h, div_pow, sq_abs, ← div_pow]
  exact h3

/-- The arc has velocity `greatCircleVel`. -/
theorem hasDerivAt_greatCircle (hρ : 0 < ρ) (t : ℝ) :
    HasDerivAt (greatCircle c u w ρ) (greatCircleVel u w ρ t) t := by
  rw [hasDerivAt_pi]
  intro i
  have h1 : HasDerivAt (fun t : ℝ => t / ρ) (1 / ρ) t := by
    simpa using (hasDerivAt_id t).div_const ρ
  have h2 := (h1.cos).mul_const (u i)
  have h3 := (h1.sin).mul_const (w i)
  have h4 := ((h2.add h3).const_mul ρ).const_add (c i)
  convert h4 using 1
  · funext t
    simp only [greatCircle, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [greatCircleVel, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp

end IsotropicDrift.Foundations
