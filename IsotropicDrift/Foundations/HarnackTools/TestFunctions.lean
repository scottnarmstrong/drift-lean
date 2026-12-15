/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import IsotropicDrift.Foundations.HarnackTools.Constants

/-! # The test functions `G`, `Z` of Step 3 (Section 9)

For `t ≠ 0, 1` and `N > 0`: if `t < 1`, `G(h) = h^{t-1}`, `Z = h^{t/2}`; if `t > 1`,
`G(h) = h min{h,N}^{t-2}`, `Z = h min{h,N}^{(t-2)/2}`. With the derivatives `G'`, `Z'` (off `h = N`)
one has `hG = Z²`, `G' = γ₀ Z'²`, `G = γ₁ Z Z'`, `hG' = γ₂ Z Z'`, where `γ₀` has the sign of `t-1`,
`|γ₀| ≥ c_t = 4|t-1|/t²` and `|γ₁|, |γ₂| ≤ m_t = 2(1 + |t|⁻¹)`. The coefficients are explicit.
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

open Real

/-- `G`. -/
@[expose] noncomputable def testG (t N h : ℝ) : ℝ :=
  if t < 1 then h ^ (t - 1) else h * min h N ^ (t - 2)

/-- `Z`. -/
@[expose] noncomputable def testZ (t N h : ℝ) : ℝ :=
  if t < 1 then h ^ (t / 2) else h * min h N ^ ((t - 2) / 2)

/-- `G'` (off `h = N`). -/
@[expose] noncomputable def testG' (t N h : ℝ) : ℝ :=
  if t < 1 ∨ h < N then (t - 1) * h ^ (t - 2) else N ^ (t - 2)

/-- `Z'` (off `h = N`). -/
@[expose] noncomputable def testZ' (t N h : ℝ) : ℝ :=
  if t < 1 ∨ h < N then t / 2 * h ^ (t / 2 - 1) else N ^ ((t - 2) / 2)

/-- `γ₀`. -/
@[expose] noncomputable def testGamma0 (t N h : ℝ) : ℝ :=
  if t < 1 ∨ h < N then 4 * (t - 1) / t ^ 2 else 1

/-- `γ₁`. -/
@[expose] noncomputable def testGamma1 (t N h : ℝ) : ℝ :=
  if t < 1 ∨ h < N then 2 / t else 1

/-- `γ₂`. -/
@[expose] noncomputable def testGamma2 (t N h : ℝ) : ℝ :=
  if t < 1 ∨ h < N then 2 * (t - 1) / t else 1

/-- The power branch: `G = h^{t-1}`, `Z = h^{t/2}`. -/
private theorem power_branch {t h : ℝ} (ht0 : t ≠ 0) (hh : 0 < h) :
    h * h ^ (t - 1) = (h ^ (t / 2)) ^ 2 ∧
    (t - 1) * h ^ (t - 2) = 4 * (t - 1) / t ^ 2 * (t / 2 * h ^ (t / 2 - 1)) ^ 2 ∧
    h ^ (t - 1) = 2 / t * h ^ (t / 2) * (t / 2 * h ^ (t / 2 - 1)) ∧
    h * ((t - 1) * h ^ (t - 2)) = 2 * (t - 1) / t * h ^ (t / 2) * (t / 2 * h ^ (t / 2 - 1)) := by
  set y := h ^ (t / 2 - 1) with hy
  have e1 : h ^ (t / 2) = h * y := by
    rw [hy, show t / 2 = 1 + (t / 2 - 1) by ring, Real.rpow_add hh, Real.rpow_one]
    ring_nf
  have e2 : h ^ (t - 2) = y ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; push_cast; ring
  have e3 : h ^ (t - 1) = h * y ^ 2 := by
    rw [← e2, show t - 1 = 1 + (t - 2) by ring, Real.rpow_add hh, Real.rpow_one]
  rw [e1, e2, e3]
  refine ⟨by ring, ?_, ?_, ?_⟩ <;> field_simp
  all_goals ring

/-- The capped branch (`t > 1`, `h > N`). -/
private theorem cap_branch {t N h : ℝ} (hN : 0 < N) :
    h * (h * N ^ (t - 2)) = (h * N ^ ((t - 2) / 2)) ^ 2 ∧
    N ^ (t - 2) = 1 * (N ^ ((t - 2) / 2)) ^ 2 ∧
    h * N ^ (t - 2) = 1 * (h * N ^ ((t - 2) / 2)) * N ^ ((t - 2) / 2) ∧
    h * N ^ (t - 2) = 1 * (h * N ^ ((t - 2) / 2)) * N ^ ((t - 2) / 2) := by
  have e : N ^ (t - 2) = (N ^ ((t - 2) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; congr 1; push_cast; ring
  rw [e]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- **The identities of Step 3.** -/
theorem test_identities {t N h : ℝ} (ht0 : t ≠ 0) (hN : 0 < N) (hh : 0 < h) (hhN : h ≠ N) :
    h * testG t N h = testZ t N h ^ 2 ∧
    testG' t N h = testGamma0 t N h * testZ' t N h ^ 2 ∧
    testG t N h = testGamma1 t N h * testZ t N h * testZ' t N h ∧
    h * testG' t N h = testGamma2 t N h * testZ t N h * testZ' t N h := by
  by_cases hc : t < 1 ∨ h < N
  · have hG : testG t N h = h ^ (t - 1) := by
      unfold testG
      split_ifs with h1
      · rfl
      · have h2 : h < N := hc.resolve_left h1
        rw [min_eq_left h2.le, show t - 1 = 1 + (t - 2) by ring, Real.rpow_add hh, Real.rpow_one]
    have hZ : testZ t N h = h ^ (t / 2) := by
      unfold testZ
      split_ifs with h1
      · rfl
      · have h2 : h < N := hc.resolve_left h1
        rw [min_eq_left h2.le, show t / 2 = 1 + (t - 2) / 2 by ring, Real.rpow_add hh,
          Real.rpow_one]
    simp only [testG', testZ', testGamma0, testGamma1, testGamma2, hc, ↓reduceIte, hG, hZ]
    obtain ⟨a, b, c, d⟩ := power_branch ht0 hh
    exact ⟨a, b, c, d⟩
  · have ht : 1 ≤ t := by by_contra h'; exact hc (Or.inl (not_le.mp h'))
    have hNh : N < h := lt_of_le_of_ne (not_lt.mp (fun h' => hc (Or.inr h'))) (Ne.symm hhN)
    have h1 : ¬ t < 1 := not_lt.mpr ht
    have hG : testG t N h = h * N ^ (t - 2) := by
      unfold testG; simp only [h1, ↓reduceIte, min_eq_right hNh.le]
    have hZ : testZ t N h = h * N ^ ((t - 2) / 2) := by
      unfold testZ; simp only [h1, ↓reduceIte, min_eq_right hNh.le]
    simp only [testG', testZ', testGamma0, testGamma1, testGamma2, hc, ↓reduceIte, hG, hZ]
    obtain ⟨a, b, c, d⟩ := cap_branch (t := t) (h := h) hN
    exact ⟨a, b, c, d⟩

/-- The sign and size of the coefficients: `γ₀` has the sign of `t-1`, `|γ₀| ≥ c_t`,
`|γ₁|, |γ₂| ≤ m_t`. -/
theorem test_gamma_bounds {t N h : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    0 < (t - 1) * testGamma0 t N h ∧ harnackCt t ≤ |testGamma0 t N h| ∧
    |testGamma1 t N h| ≤ harnackMt t ∧ |testGamma2 t N h| ≤ harnackMt t := by
  have ht2 : 0 < t ^ 2 := by positivity
  have hat : 0 < |t| := abs_pos.mpr ht0
  have hat1 : 0 < |t - 1| := abs_pos.mpr (sub_ne_zero.mpr ht1)
  by_cases hc : t < 1 ∨ h < N
  · simp only [testGamma0, testGamma1, testGamma2, hc, ↓reduceIte, harnackCt, harnackMt]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (t - 1) * (4 * (t - 1) / t ^ 2) = 4 * (t - 1) ^ 2 / t ^ 2 := by ring
      rw [this]; positivity
    · rw [abs_div, abs_mul, abs_of_pos ht2, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_le_iff₀ hat]
      have : 2 * (1 + |t|⁻¹) * |t| = 2 * |t| + 2 := by field_simp
      rw [this]; nlinarith
    · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_le_iff₀ hat]
      have : 2 * (1 + |t|⁻¹) * |t| = 2 * |t| + 2 := by field_simp
      rw [this]
      have := abs_sub t 1
      simp only [abs_one] at this
      nlinarith
  · have ht : 1 ≤ t := by by_contra h'; exact hc (Or.inl (not_le.mp h'))
    have ht' : 1 < t := lt_of_le_of_ne ht (Ne.symm ht1)
    simp only [testGamma0, testGamma1, testGamma2, hc, ↓reduceIte, harnackCt, harnackMt]
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · rw [abs_one, div_le_one ht2, abs_of_pos (by linarith : 0 < t - 1)]; nlinarith [sq_nonneg (t - 2)]
    · rw [abs_one, abs_of_pos (by linarith : 0 < t)]
      have : (0 : ℝ) < t⁻¹ := by positivity
      linarith
    · rw [abs_one, abs_of_pos (by linarith : 0 < t)]
      have : (0 : ℝ) < t⁻¹ := by positivity
      linarith

private theorem hasDerivAt_pow_branch {a h : ℝ} (hh : 0 < h) :
    HasDerivAt (fun x : ℝ => x ^ a) (a * h ^ (a - 1)) h :=
  Real.hasDerivAt_rpow_const (Or.inl hh.ne')

/-- `G' ` is the derivative of `G` off `h = N`. -/
theorem hasDerivAt_testG {t N h : ℝ} (hh : 0 < h) (hhN : h ≠ N) :
    HasDerivAt (testG t N) (testG' t N h) h := by
  by_cases ht : t < 1
  · have hfun : testG t N = fun x => x ^ (t - 1) := by
      funext x; simp only [testG, ht, ↓reduceIte]
    rw [hfun]
    have := hasDerivAt_pow_branch (a := t - 1) hh
    simpa only [testG', ht, true_or, ↓reduceIte, show t - 1 - 1 = t - 2 by ring] using this
  · by_cases hlt : h < N
    · have hev : (fun x => x ^ (t - 1)) =ᶠ[nhds h] testG t N := by
        filter_upwards [Iio_mem_nhds hlt, Ioi_mem_nhds hh] with x hx hx0
        simp only [testG, ht, ↓reduceIte, min_eq_left (le_of_lt (Set.mem_Iio.mp hx))]
        rw [show t - 1 = 1 + (t - 2) by ring, Real.rpow_add hx0, Real.rpow_one]
      have := (hasDerivAt_pow_branch (a := t - 1) hh).congr_of_eventuallyEq hev.symm
      simpa only [testG', hlt, or_true, ↓reduceIte, show t - 1 - 1 = t - 2 by ring] using this
    · have hgt : N < h := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hhN)
      have hev : (fun x => x * N ^ (t - 2)) =ᶠ[nhds h] testG t N := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        simp only [testG, ht, ↓reduceIte, min_eq_right (le_of_lt (Set.mem_Ioi.mp hx))]
      have := ((hasDerivAt_id h).mul_const (N ^ (t - 2))).congr_of_eventuallyEq hev.symm
      simpa only [testG', ht, hlt, or_self, ↓reduceIte, one_mul] using this

/-- `Z'` is the derivative of `Z` off `h = N`. -/
theorem hasDerivAt_testZ {t N h : ℝ} (hh : 0 < h) (hhN : h ≠ N) :
    HasDerivAt (testZ t N) (testZ' t N h) h := by
  by_cases ht : t < 1
  · have hfun : testZ t N = fun x => x ^ (t / 2) := by
      funext x; simp only [testZ, ht, ↓reduceIte]
    rw [hfun]
    have := hasDerivAt_pow_branch (a := t / 2) hh
    simpa only [testZ', ht, true_or, ↓reduceIte] using this
  · by_cases hlt : h < N
    · have hev : (fun x => x ^ (t / 2)) =ᶠ[nhds h] testZ t N := by
        filter_upwards [Iio_mem_nhds hlt, Ioi_mem_nhds hh] with x hx hx0
        simp only [testZ, ht, ↓reduceIte, min_eq_left (le_of_lt (Set.mem_Iio.mp hx))]
        rw [show t / 2 = 1 + (t - 2) / 2 by ring, Real.rpow_add hx0, Real.rpow_one]
      have := (hasDerivAt_pow_branch (a := t / 2) hh).congr_of_eventuallyEq hev.symm
      simpa only [testZ', hlt, or_true, ↓reduceIte] using this
    · have hgt : N < h := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hhN)
      have hev : (fun x => x * N ^ ((t - 2) / 2)) =ᶠ[nhds h] testZ t N := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        simp only [testZ, ht, ↓reduceIte, min_eq_right (le_of_lt (Set.mem_Ioi.mp hx))]
      have := ((hasDerivAt_id h).mul_const (N ^ ((t - 2) / 2))).congr_of_eventuallyEq hev.symm
      simpa only [testZ', ht, hlt, or_self, ↓reduceIte, one_mul] using this

end IsotropicDrift.Foundations.HarnackTools
