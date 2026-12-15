/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.ConvexDomain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Undifferentiated kernel of the round homotopy

Section 4 of an earlier version (e.homotopy) and Section 11 of an earlier version
(proof of P.4). We bound the ray integral after the change to the source variable
and prove its vanishing outside the round ball.
-/

public section

namespace IsotropicDrift.Foundations.Bogovskii

open PDE MeasureTheory Set

/-- The vector kernel in the source-variable form of the supported round
homotopy. The skew entries pair this vector with the source field by
`Kᵢ Fⱼ - Kⱼ Fᵢ`. -/
@[expose] noncomputable def roundHomotopyKernel {d : ℕ}
    (θ : Vec d → ℝ) (x z : Vec d) : Vec d :=
  (∫ v in Ioi (0 : ℝ), v * (1 + v) ^ (d - 2) * θ (x + v • (x - z))) • (x - z)

private theorem ray_displacement {d : ℕ} (c x z : Vec d) (v : ℝ) :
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
      rw [← sub_eq_add_neg, ← ray_displacement, vecEuclideanNorm_smul,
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

/-- On a ball of any radius, a density bounded by `M / R^d` and vanishing
outside the ball yields a skew-homotopy kernel bounded by a dimensional
multiple of `M / |x - z|^(d-1)`. -/
theorem vecEuclideanNorm_roundHomotopyKernel_le {k : ℕ}
    {θ : Vec (k + 2) → ℝ} (hθ : Continuous θ) {c x z : Vec (k + 2)}
    {R M : ℝ} (hR : 0 < R)
    (hzero : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hM : ∀ y, |θ y| ≤ M / R ^ (k + 2))
    (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R) (hxz : x ≠ z) :
    vecEuclideanNorm (roundHomotopyKernel θ x z) ≤
      2 * 4 ^ (k + 1) * M / vecEuclideanNorm (x - z) ^ (k + 1) := by
  simpa only [roundHomotopyKernel, Nat.add_sub_cancel, pow_one] using
    norm_weighted_ray_le (a := 1) (b := k) (by omega) hθ hR hzero hM hx hz hxz

/-- The top-degree kernel of Costabel–McIntosh (1.2), in the parameter
`v = r / |x-z| - 1`. It pairs with a scalar datum for divergence inversion. -/
@[expose] noncomputable def bogovskiiKernel {d : ℕ}
    (θ : Vec d → ℝ) (x z : Vec d) : Vec d :=
  (∫ v in Ioi (0 : ℝ), (1 + v) ^ (d - 1) * θ (x + v • (x - z))) • (x - z)

/-- The undifferentiated Bogovskiĭ kernel on a round ball has the same
scale-invariant order-one size bound as the skew-homotopy kernel. -/
theorem vecEuclideanNorm_bogovskiiKernel_le {k : ℕ}
    {θ : Vec (k + 2) → ℝ} (hθ : Continuous θ) {c x z : Vec (k + 2)}
    {R M : ℝ} (hR : 0 < R)
    (hzero : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hM : ∀ y, |θ y| ≤ M / R ^ (k + 2))
    (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R) (hxz : x ≠ z) :
    vecEuclideanNorm (bogovskiiKernel θ x z) ≤
      2 * 4 ^ (k + 1) * M / vecEuclideanNorm (x - z) ^ (k + 1) := by
  simpa only [bogovskiiKernel, show k + 2 - 1 = k + 1 by omega, pow_zero, one_mul] using
    norm_weighted_ray_le (a := 0) (b := k + 1) (zero_add _) hθ hR hzero hM hx hz hxz

/-- If the source and the density lie inside a round ball, the kernel
vanishes at every observation point outside that ball. -/
theorem roundHomotopyKernel_eq_zero_of_notMem_ball {d : ℕ}
    {θ : Vec d → ℝ} {c x z : Vec d} {R : ℝ} (hR : 0 < R)
    (hzero : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hx : x ∉ euclideanBall c R) (hz : z ∈ euclideanBall c R) :
    roundHomotopyKernel θ x z = 0 := by
  have hzeroInt : ∫ v in Ioi (0 : ℝ), v * (1 + v) ^ (d - 2) *
      θ (x + v • (x - z)) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)]
    · exact integral_zero _ _
    intro v hv
    have hv0 : 0 < v := hv
    have hone : 0 < 1 + v := by positivity
    have hy : x + v • (x - z) ∉ euclideanBall c R := by
      intro hy
      apply hx
      have hsum : (1 + v)⁻¹ + v / (1 + v) = 1 := by field_simp
      have hconv := (isOpenBoundedConvexDomain_euclideanBall c hR).convex hy hz
        (inv_nonneg.mpr hone.le) (div_nonneg hv0.le hone.le) hsum
      have hpoint :
          (1 + v)⁻¹ • (x + v • (x - z)) + (v / (1 + v)) • z = x := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp
        ring
      exact hpoint ▸ hconv
    simp only [hzero _ hy, mul_zero]
  rw [roundHomotopyKernel, hzeroInt, zero_smul]

end IsotropicDrift.Foundations.Bogovskii
