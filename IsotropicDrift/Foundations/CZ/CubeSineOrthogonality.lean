/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.CubeSineTrace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! # Orthogonality of cube sine modes

Section 16 of an earlier version. The product modes are
orthonormal for ordinary Lebesgue measure on the cube.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.CZ

open PDE

private theorem integral_cos_integer_frequency (a : ℝ) {R : ℝ} (hR : 0 < R) (n : ℤ) :
    (∫ t in a..(a + R), Real.cos (Real.pi * n / R * (t - a))) = if n = 0 then R else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [ite_eq_right hn]
  let b := Real.pi * (n : ℝ) / R
  have hb : b ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hn)) hR.ne'
  have hd (t : ℝ) : HasDerivAt (fun x => Real.sin (b * (x - a)) / b)
      (Real.cos (b * (t - a))) t := by
    have hlin : HasDerivAt (fun x => b * (x - a)) b t := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id t).sub_const a).const_mul b)
    have h := ((Real.hasDerivAt_sin _).comp t hlin).div_const b
    simpa only [Function.comp_apply, mul_div_cancel_right₀ _ hb] using h
  change (∫ t in a..(a + R), Real.cos (b * (t - a))) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [sub_self, mul_zero, Real.sin_zero, zero_div, sub_zero, add_sub_cancel_left]
  have heq : b * R = (n : ℝ) * Real.pi := by
    dsimp only [b]
    rw [div_mul_cancel₀ _ hR.ne', mul_comm]
  rw [heq, Real.sin_int_mul_pi, zero_div]

private theorem integral_sin_frequency_mul (a : ℝ) {R : ℝ} (hR : 0 < R) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    (∫ t in Ioo a (a + R), Real.sin (cubeSineFrequency R m * (t - a)) *
        Real.sin (cubeSineFrequency R n * (t - a))) = if m = n then R / 2 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [hR])]
  let c (k : ℤ) (t : ℝ) := Real.cos (Real.pi * k / R * (t - a))
  have hfun (t : ℝ) :
      Real.sin (cubeSineFrequency R m * (t - a)) * Real.sin (cubeSineFrequency R n * (t - a)) =
        (c (m - n) t - c (m + n) t) / 2 := by
    unfold cubeSineFrequency
    have hsub : Real.pi * ((m : ℝ) - n) / R * (t - a) =
        Real.pi * (m : ℝ) / R * (t - a) - Real.pi * (n : ℝ) / R * (t - a) := by ring
    have hadd : Real.pi * ((m : ℝ) + n) / R * (t - a) =
        Real.pi * (m : ℝ) / R * (t - a) + Real.pi * (n : ℝ) / R * (t - a) := by ring
    simp only [c, Int.cast_sub, Int.cast_add, Int.cast_natCast]
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub]
  · dsimp only [c]
    rw [integral_cos_integer_frequency a hR ((m : ℤ) - n),
      integral_cos_integer_frequency a hR ((m : ℤ) + n)]
    have hs : (m : ℤ) + n ≠ 0 := by omega
    by_cases he : m = n
    · simp [he, hn.ne']
    · have hd : (m : ℤ) - n ≠ 0 := by omega
      simp [he, hs, hd]
  · apply Continuous.intervalIntegrable
    dsimp only [c]
    fun_prop
  · apply Continuous.intervalIntegrable
    dsimp only [c]
    fun_prop

/-- The Lebesgue inner product of positive-index sine modes is their
Kronecker delta on the cube of side (R). -/
theorem integral_cube_dirichlet_sine_mul {d : ℕ} (z : Vec d) {R : ℝ} (hR : 0 < R)
    (k l : Fin d → ℕ) (hk : ∀ i, 0 < k i) (hl : ∀ i, 0 < l i) :
    (∫ x in Extension.openCube z (R / 2), cubeDirichletSine z R k x * cubeDirichletSine z R l x) =
      if k = l then 1 else 0 := by
  classical
  let a := fun i => z i - R / 2
  let A := fun i => Ioo (a i) (a i + R)
  let f (i : Fin d) (t : ℝ) :=
    Real.sin (cubeSineFrequency R (k i) * (t - a i)) *
      Real.sin (cubeSineFrequency R (l i) * (t - a i))
  have hprod (x : Vec d) : cubeDirichletSine z R k x * cubeDirichletSine z R l x =
      (2 / R) ^ d * ∏ i, f i (x i) := by
    rw [cube_dirichlet_sine_apply, cube_dirichlet_sine_apply, mul_mul_mul_comm, ← mul_pow,
      Real.mul_self_sqrt (by positivity), ← Finset.prod_mul_distrib]
  have hU : Extension.openCube z (R / 2) = Set.univ.pi A := by
    unfold Extension.openCube Homogenization.Box
    congr 1
    funext i
    congr 1
    dsimp only [a]
    ring
  simp_rw [hprod, integral_const_mul, hU, volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod]
  simp_rw [show ∀ i, (∫ t in A i, f i t) = if k i = l i then R / 2 else 0
    from fun i => integral_sin_frequency_mul (a i) hR (hk i) (hl i)]
  by_cases hkl : k = l
  · subst l
    rw [ite_eq_left rfl]
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
    rw [show (2 / R : ℝ) * (R / 2) = 1 by field_simp, one_pow]
  · have hi : ∃ i, k i ≠ l i := by
      by_contra h
      push Not at h
      exact hkl (funext h)
    obtain ⟨i, hi⟩ := hi
    rw [ite_eq_right hkl, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]

end IsotropicDrift.Foundations.CZ
