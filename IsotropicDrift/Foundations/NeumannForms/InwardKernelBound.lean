/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.InwardDualKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Size bound for the inward kernel

`|K(x,z)| ≤ C |x - z|^{1-d}` for `x, z` in a ball `B_R(c)` and a density `θ` with `|θ| ≤ M / R^d`
vanishing off the ball. The ray integral is that of `Bogovskii.roundHomotopyKernel` with the roles of
`x` and `z` exchanged, and exponents `(a, b) = (d-2, 1)` in place of `(1, d-2)`.

The estimate on the ray integral is the one of `Bogovskii.RoundKernel` (private there), with `(a,b)`
general, `a + b = d - 1`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.NeumannForms

open PDE

private theorem ray_displacement' {d : ℕ} (c x z : Vec d) (v : ℝ) :
    v • (x - z) = (x + v • (x - z) - c) - (x - c) := by
  abel

private theorem ray_integrand_abs_le {a b : ℕ} {M L v w : ℝ}
    (hv : v ∈ Ioc 0 L) (hw : |w| ≤ M) :
    |v ^ a * (1 + v) ^ b * w| ≤ L ^ a * (1 + L) ^ b * M := by
  have hv0 : 0 ≤ v := hv.1.le
  have hvL : v ≤ L := hv.2
  have hL : 0 ≤ L := hv0.trans hvL
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hv0 a),
    abs_of_nonneg (by positivity : 0 ≤ (1 + v) ^ b)]
  gcongr

private theorem abs_weighted_ray_le {k a b : ℕ}
    {θ : Vec (k + 2) → ℝ} (hθ : Continuous θ) {c x z : Vec (k + 2)}
    {R M : ℝ} (hR : 0 < R)
    (hzero : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hM : ∀ y, |θ y| ≤ M / R ^ (k + 2))
    (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R) (hxz : x ≠ z) :
    |∫ v in Ioi (0 : ℝ), v ^ a * (1 + v) ^ b * θ (x + v • (x - z))| ≤
      (2 * R / vecEuclideanNorm (x - z)) * ((2 * R / vecEuclideanNorm (x - z)) ^ a *
        (1 + 2 * R / vecEuclideanNorm (x - z)) ^ b * (M / R ^ (k + 2))) := by
  let q := vecEuclideanNorm (x - z)
  have hq : 0 < q := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have hxR := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
  have hzR := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hz
  have hqR : q ≤ 2 * R := by
    have h := vecEuclideanNorm_add_le (x - c) (c - z)
    rw [show x - c + (c - z) = x - z by abel, vecEuclideanNorm_sub_comm c z] at h
    exact h.trans (by linarith only [hxR, hzR])
  let L := 2 * R / q
  have hL : 1 ≤ L := (le_div_iff₀ hq).2 (by simpa only [one_mul] using hqR)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  let f : ℝ → ℝ := fun v => v ^ a * (1 + v) ^ b * θ (x + v • (x - z))
  have hout (v : ℝ) (hv : L < v) : f v = 0 := by
    have hv0 : 0 ≤ v := hL0.trans hv.le
    have hfar : 2 * R < v * q := (div_lt_iff₀ hq).mp hv
    have hy : x + v • (x - z) ∉ euclideanBall c R := by
      intro hy
      have hyR := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
      have hd := vecEuclideanNorm_add_le (x + v • (x - z) - c) (-(x - c))
      rw [← sub_eq_add_neg, ← ray_displacement', vecEuclideanNorm_smul,
        abs_of_nonneg hv0, vecEuclideanNorm_neg] at hd
      change v * q ≤ _ at hd
      linarith only [hd, hfar, hyR, hxR]
    simp only [f, hzero _ hy, mul_zero]
  have hcut : Set.EqOn f ((Ioc 0 L).indicator f) (Ioi 0) := by
    intro v hv
    by_cases h : v ≤ L
    · exact (indicator_of_mem (show v ∈ Ioc 0 L from ⟨hv, h⟩) f).symm
    · rw [hout v (lt_of_not_ge h), indicator_of_notMem (fun hv' => h hv'.2)]
  have hInt : ∫ v in Ioi (0 : ℝ), f v = ∫ v in Ioc 0 L, f v := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcut, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (fun _ h => h.1)]
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  have hfint : IntegrableOn f (Ioc 0 L) :=
    ((hf.continuousOn.intervalIntegrable_of_Icc hL0).1)
  let B := L ^ a * (1 + L) ^ b * (M / R ^ (k + 2))
  have hBound : |∫ v in Ioi (0 : ℝ), f v| ≤ L * B := by
    rw [hInt]
    calc
      |∫ v in Ioc (0 : ℝ) L, f v| ≤ ∫ v in Ioc (0 : ℝ) L, |f v| :=
        by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
      _ ≤ ∫ _ in Ioc (0 : ℝ) L, B :=
        setIntegral_mono_on hfint.norm (integrableOn_const (by simp [Real.volume_Ioc]))
          measurableSet_Ioc (fun v hv => ray_integrand_abs_le hv (hM _))
      _ = L * B := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hL0, smul_eq_mul]
  exact hBound

private theorem norm_weighted_ray_le {k a b : ℕ} (hab : a + b = k + 1)
    {θ : Vec (k + 2) → ℝ} (hθ : Continuous θ) {c x z : Vec (k + 2)}
    {R M : ℝ} (hR : 0 < R)
    (hzero : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hM : ∀ y, |θ y| ≤ M / R ^ (k + 2))
    (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R) (hxz : x ≠ z) :
    vecEuclideanNorm
      ((∫ v in Ioi (0 : ℝ), v ^ a * (1 + v) ^ b * θ (x + v • (x - z))) • (x - z)) ≤
      2 * 4 ^ (k + 1) * M / vecEuclideanNorm (x - z) ^ (k + 1) := by
  let q := vecEuclideanNorm (x - z)
  have hq : 0 < q := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have hxR := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
  have hzR := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hz
  have hqR : q ≤ 2 * R := by
    have h := vecEuclideanNorm_add_le (x - c) (c - z)
    rw [show x - c + (c - z) = x - z by abel, vecEuclideanNorm_sub_comm c z] at h
    exact h.trans (by linarith only [hxR, hzR])
  let L := 2 * R / q
  have hL : 1 ≤ L := (le_div_iff₀ hq).2 (by simpa only [one_mul] using hqR)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  let f : ℝ → ℝ := fun v => v ^ a * (1 + v) ^ b * θ (x + v • (x - z))
  have hout (v : ℝ) (hv : L < v) : f v = 0 := by
    have hv0 : 0 ≤ v := hL0.trans hv.le
    have hfar : 2 * R < v * q := (div_lt_iff₀ hq).mp hv
    have hy : x + v • (x - z) ∉ euclideanBall c R := by
      intro hy
      have hyR := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
      have hd := vecEuclideanNorm_add_le (x + v • (x - z) - c) (-(x - c))
      rw [← sub_eq_add_neg, ← ray_displacement', vecEuclideanNorm_smul,
        abs_of_nonneg hv0, vecEuclideanNorm_neg] at hd
      change v * q ≤ _ at hd
      linarith only [hd, hfar, hyR, hxR]
    simp only [f, hzero _ hy, mul_zero]
  have hcut : Set.EqOn f ((Ioc 0 L).indicator f) (Ioi 0) := by
    intro v hv
    by_cases h : v ≤ L
    · exact (indicator_of_mem (show v ∈ Ioc 0 L from ⟨hv, h⟩) f).symm
    · rw [hout v (lt_of_not_ge h), indicator_of_notMem (fun hv' => h hv'.2)]
  have hInt : ∫ v in Ioi (0 : ℝ), f v = ∫ v in Ioc 0 L, f v := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcut, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (fun _ h => h.1)]
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  have hfint : IntegrableOn f (Ioc 0 L) :=
    ((hf.continuousOn.intervalIntegrable_of_Icc hL0).1)
  let B := L ^ a * (1 + L) ^ b * (M / R ^ (k + 2))
  have hBound : |∫ v in Ioi (0 : ℝ), f v| ≤ L * B := by
    rw [hInt]
    calc
      |∫ v in Ioc (0 : ℝ) L, f v| ≤ ∫ v in Ioc (0 : ℝ) L, |f v| :=
        by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
      _ ≤ ∫ _ in Ioc (0 : ℝ) L, B :=
        setIntegral_mono_on hfint.norm (integrableOn_const (by simp [Real.volume_Ioc]))
          measurableSet_Ioc (fun v hv => ray_integrand_abs_le hv (hM _))
      _ = L * B := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hL0, smul_eq_mul]
  have hM0 : 0 ≤ M := by
    have h := (abs_nonneg _).trans (hM c)
    simpa only [zero_mul] using (le_div_iff₀ (pow_pos hR _)).mp h
  have hb : b ≤ k + 1 := by omega
  have hmajor : L * B ≤ L * (L ^ a * (2 * L) ^ b * (M / R ^ (k + 2))) := by
    dsimp only [B]
    gcongr
    linarith only [hL]
  have hcalc : L * (L ^ a * (2 * L) ^ b * (M / R ^ (k + 2))) * q ≤
      2 * 4 ^ (k + 1) * M / q ^ (k + 1) := by
    calc
      _ = 2 ^ b * L ^ (k + 2) * (M / R ^ (k + 2)) * q := by
        rw [mul_pow, show k + 2 = (a + b) + 1 by omega, pow_succ L, pow_add L]
        ring
      _ ≤ 2 ^ (k + 1) * L ^ (k + 2) * (M / R ^ (k + 2)) * q := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb) (by positivity))
            (by positivity)) hq.le
      _ = _ := by
        dsimp only [L]
        rw [div_pow, mul_pow, pow_succ (2 : ℝ) (k + 1), pow_succ q]
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        field_simp
  rw [vecEuclideanNorm_smul]
  change |∫ v in Ioi (0 : ℝ), f v| * q ≤ _
  exact (mul_le_mul_of_nonneg_right (hBound.trans hmajor) hq.le).trans hcalc


/-- On a ball of any radius, a density bounded by `M / R^d` and vanishing outside the ball yields an
inward kernel bounded by a dimensional multiple of `M / |x - z|^(d-1)`. -/
theorem vecEuclideanNorm_inwardKernel_le {k : ℕ}
    {θ : Vec (k + 2) → ℝ} (hθ : Continuous θ) {c x z : Vec (k + 2)}
    {R M : ℝ} (hR : 0 < R)
    (hzero : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hM : ∀ y, |θ y| ≤ M / R ^ (k + 2))
    (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R) (hxz : x ≠ z) :
    vecEuclideanNorm (inwardKernel θ x z) ≤
      2 * 4 ^ (k + 1) * M / vecEuclideanNorm (x - z) ^ (k + 1) := by
  have h := norm_weighted_ray_le (a := k) (b := 1) (k := k) rfl hθ hR hzero hM hz hx hxz.symm
  rw [vecEuclideanNorm_sub_comm z x] at h
  have hk : inwardKernel θ x z = -((∫ v in Ioi (0 : ℝ), v ^ k * (1 + v) ^ 1 * θ (z + v • (z - x))) •
      (z - x)) := by
    have hw : inwardWeight θ x z = ∫ v in Ioi (0 : ℝ), v ^ k * (1 + v) ^ 1 * θ (z + v • (z - x)) := by
      unfold inwardWeight
      simp only [Nat.add_sub_cancel, pow_one]
      congr 1
      funext v
      ring
    unfold inwardKernel
    rw [hw, ← neg_sub z x, smul_neg]
  rw [hk, vecEuclideanNorm_neg]
  exact h

/-- The scalar kernel of the pullback average has size `M 2^{d-1} / (R |x-z|^{d-1})`. -/
theorem abs_inwardScalarKernel_le {k : ℕ}
    {θ : Vec (k + 2) → ℝ} (hθ : Continuous θ) {c x z : Vec (k + 2)}
    {R M : ℝ} (hR : 0 < R)
    (hzero : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hM : ∀ y, |θ y| ≤ M / R ^ (k + 2))
    (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R) (hxz : x ≠ z) :
    |inwardScalarKernel θ x z| ≤ 2 ^ (k + 1) * M / (R * vecEuclideanNorm (x - z) ^ (k + 1)) := by
  have h := abs_weighted_ray_le (a := k) (b := 0) (k := k) hθ hR hzero hM hx hz hxz
  have hq : 0 < vecEuclideanNorm (x - z) := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have he : inwardScalarKernel θ x z = ∫ v in Ioi (0 : ℝ), v ^ k * (1 + v) ^ 0 * θ (x + v • (x - z)) := by
    unfold inwardScalarKernel
    simp only [Nat.add_sub_cancel, pow_zero, mul_one]
  rw [he]
  refine h.trans (le_of_eq ?_)
  rw [pow_zero, mul_one]
  have hR' : R ≠ 0 := hR.ne'
  have hq' : vecEuclideanNorm (x - z) ≠ 0 := hq.ne'
  rw [div_pow]
  field_simp
  ring

end IsotropicDrift.Foundations.NeumannForms
