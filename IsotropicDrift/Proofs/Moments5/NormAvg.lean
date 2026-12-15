/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Normalized norms on subsets (Section 14)

For `B ⊆ A`, `‖f‖_{L̲^p(B)}^p ≤ (|A|/|B|) ‖f‖_{L̲^p(A)}^p`, hence
`‖f‖_{L̲^p(B)} ≤ (|A|/|B|)^{1/p} ‖f‖_{L̲^p(A)}`; and a bound on `‖f‖_{L̲^p(U)}` bounds the integral of
`‖f‖^p` over `U`. Ported from the module (`Moments3/Norms.lean`,
`momRatio_avgLpNorm_pow`, `momRatio_lintegral_le`), adapted.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The `p`-th power of the normalized norm is the average of the `p`-th power. -/
theorem sparse_avgLpNorm_pow {p : ℕ} (hp : p ≠ 0) {U : Set (Vec d)}
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U)) :
    avgLpNorm p U f ^ p = (volume U)⁻¹ * ∫⁻ x in U, ‖f x‖ₑ ^ p := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume U)⁻¹ • volume.restrict U) (f := f)
    (p := (p : NNReal)) (by exact_mod_cast hp) (hf.smul_measure _)
  simp only [NNReal.coe_natCast, ENNReal.rpow_natCast, ENNReal.coe_natCast] at h
  rw [avgLpNorm, h, lintegral_smul_measure, smul_eq_mul]

/-- A finite bound on the normalized norm bounds the integral of the `p`-th power. -/
theorem sparse_lintegral_le {p : ℕ} (hp : p ≠ 0) {U : Set (Vec d)}
    (hU0 : volume U ≠ 0) (hU : volume U ≠ ∞) {f : Vec d → ℝ} {M : ℝ≥0∞} (hM : M ≠ ∞)
    (h : avgLpNorm p U f ≤ M) : ∫⁻ x in U, ‖f x‖ₑ ^ p ≤ volume U * M ^ p := by
  have hfm : AEStronglyMeasurable f ((volume U)⁻¹ • volume.restrict U) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top hM h)
  have hfm' : AEStronglyMeasurable f (volume.restrict U) :=
    hfm.mono_ac (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr hU))
  have h1 := pow_le_pow_left₀ zero_le h p
  rw [sparse_avgLpNorm_pow hp hfm'] at h1
  have h2 := mul_le_mul_right h1 (volume U)
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hU0 hU, one_mul] at h2

/-- Monotonicity of the normalized norm under inclusion, `p`-th power form. -/
theorem sparse_avg_pow_mono {p : ℕ} (hp : p ≠ 0) {A B : Set (Vec d)} (hBA : B ⊆ A)
    (hB0 : volume B ≠ 0) (hA : volume A ≠ ∞) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict A)) :
    avgLpNorm p B f ^ p ≤ (volume A / volume B) * avgLpNorm p A f ^ p := by
  have hA0 : volume A ≠ 0 := fun h => hB0 (measure_mono_null hBA h)
  have hfB : AEStronglyMeasurable f (volume.restrict B) := hf.mono_measure (Measure.restrict_mono_set _ hBA)
  rw [sparse_avgLpNorm_pow hp hfB, sparse_avgLpNorm_pow hp hf]
  have h1 : ∫⁻ x in B, ‖f x‖ₑ ^ p ≤ ∫⁻ x in A, ‖f x‖ₑ ^ p := lintegral_mono_set hBA
  calc (volume B)⁻¹ * ∫⁻ x in B, ‖f x‖ₑ ^ p ≤ (volume B)⁻¹ * ∫⁻ x in A, ‖f x‖ₑ ^ p :=
        mul_le_mul_right h1 _
    _ = (volume A / volume B) * ((volume A)⁻¹ * ∫⁻ x in A, ‖f x‖ₑ ^ p) := by
        have key : volume A * (volume A)⁻¹ = 1 := ENNReal.mul_inv_cancel hA0 hA
        rw [div_eq_mul_inv]
        calc (volume B)⁻¹ * ∫⁻ x in A, ‖f x‖ₑ ^ p
            = (volume B)⁻¹ * ((volume A * (volume A)⁻¹) * ∫⁻ x in A, ‖f x‖ₑ ^ p) := by
              rw [key, one_mul]
          _ = _ := by ring

/-- Monotonicity of the normalized norm under inclusion, real form:
`‖f‖_{L̲^p(B)} ≤ (|A|/|B|)^{1/p} ‖f‖_{L̲^p(A)}`. -/
theorem sparse_avg_mono_real {p : ℕ} (hp : p ≠ 0) {A B : Set (Vec d)} (hBA : B ⊆ A)
    (hB0 : volume B ≠ 0) (hA : volume A ≠ ∞) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict A)) (hfin : avgLpNorm p A f ≠ ∞) :
    (avgLpNorm p B f).toReal ≤
      ((volume A).toReal / (volume B).toReal) ^ (1 / (p : ℝ)) * (avgLpNorm p A f).toReal := by
  have h := sparse_avg_pow_mono hp hBA hB0 hA hf
  have hfinB : avgLpNorm p B f ≠ ∞ := by
    intro hB
    have : (⊤ : ℝ≥0∞) ^ p ≤ (volume A / volume B) * avgLpNorm p A f ^ p := hB ▸ h
    rw [ENNReal.top_pow hp] at this
    have hne : (volume A / volume B) * avgLpNorm p A f ^ p ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.div_ne_top hA hB0) (ENNReal.pow_ne_top hfin)
    exact hne (top_le_iff.mp this)
  have hAne : volume A ≠ 0 := fun h0 => hB0 (measure_mono_null hBA h0)
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.div_ne_top hA hB0)
    (ENNReal.pow_ne_top hfin)) h
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow] at h2
  set a := (avgLpNorm p B f).toReal
  set b := (avgLpNorm p A f).toReal
  set q := (volume A).toReal / (volume B).toReal
  have hq : 0 ≤ q := by positivity
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hroot : ((q ^ (1 / (p : ℝ))) * b) ^ p = q * b ^ p := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq]
    rw [one_div, inv_mul_cancel₀ hp'.ne', Real.rpow_one]
  refine le_of_pow_le_pow_left₀ hp (by positivity) ?_
  rw [hroot]; exact h2

/-- The unnormalized norm in terms of the normalized one:
`‖f‖_{L^p(U)} = |U|^{1/p} ‖f‖_{L̲^p(U)}`. -/
theorem sparse_eLp_eq {p : ℕ} {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hU : volume U ≠ ∞) (f : Vec d → ℝ) :
    eLpNorm f p (volume.restrict U) = (volume U) ^ (1 / (p : ℝ)) * avgLpNorm p U f := by
  have hc : (volume U)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hU
  have he : (1 / (p : ℝ≥0∞)).toReal = 1 / (p : ℝ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast]; simp
  have key : (volume U) ^ (1 / (p : ℝ)) * ((volume U)⁻¹) ^ (1 / (p : ℝ)) = 1 := by
    rw [← ENNReal.mul_rpow_of_ne_top hU (ENNReal.inv_ne_top.mpr hU0),
      ENNReal.mul_inv_cancel hU0 hU, ENNReal.one_rpow]
  rw [avgLpNorm, eLpNorm_smul_measure_of_ne_zero hc, smul_eq_mul, he, ← mul_assoc, key, one_mul]

end IsotropicDrift.Construction

end
