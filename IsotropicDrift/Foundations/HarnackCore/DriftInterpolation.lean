/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackTools.Constants
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Drift interpolation

Hölder and interpolation for the two drift pieces in Section 9 of an earlier version.
-/

public section

open PDE MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

private theorem eLpNorm_interpolate {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    {p q r a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hexp : a / p + b / q = r⁻¹) :
    eLpNorm f (ENNReal.ofReal r) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ ^ a * eLpNorm f (ENNReal.ofReal q) μ ^ b := by
  let f₁ (x : α) := ‖f x‖ ^ a
  let f₂ (x : α) := ‖f x‖ ^ b
  have hf₁ : AEStronglyMeasurable f₁ μ := (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hf₂ : AEStronglyMeasurable f₂ μ := (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hH : Real.HolderTriple (p / a) (q / b) r := by
    refine ⟨?_, div_pos hp ha, div_pos hq hb⟩
    simpa only [inv_div] using hexp
  let : ENNReal.HolderTriple (ENNReal.ofReal (p / a)) (ENNReal.ofReal (q / b))
      (ENNReal.ofReal r) := hH.ennrealOfReal
  have hh := eLpNorm_smul_le_mul_eLpNorm hf₁ hf₂
    (p := ENNReal.ofReal (p / a)) (q := ENNReal.ofReal (q / b)) (r := ENNReal.ofReal r)
  have hprod : f₁ • f₂ = fun x => ‖f x‖ := by
    ext x
    change ‖f x‖ ^ a * ‖f x‖ ^ b = ‖f x‖
    rw [← Real.rpow_add' (norm_nonneg _) (by linarith : a + b ≠ 0), hab, Real.rpow_one]
  have hrexp (x s : ℝ) (hx : 0 < x) (hs : 0 < s) :
      ENNReal.ofReal (x / s) * ENNReal.ofReal s = ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_mul (div_pos hx hs).le, div_mul_cancel₀ _ hs.ne']
  rw [hprod, eLpNorm_norm f hf, show f₁ = (fun x => ‖f x‖ ^ a) from rfl,
    show f₂ = (fun x => ‖f x‖ ^ b) from rfl,
    eLpNorm_norm_rpow f hf ha, eLpNorm_norm_rpow f hf hb,
    hrexp p a hp ha, hrexp q b hq hb] at hh
  exact hh

/-- The exterior interpolation of Section 9 of an earlier version, between exponents `2` and `2κ`. -/
theorem exterior_interpolation {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    {d : ℕ} (hd : 3 ≤ d) :
    eLpNorm f (ENNReal.ofReal (2 * d / ((d : ℝ) - 1))) μ ≤
      eLpNorm f 2 μ ^ (1 / 3 : ℝ) *
        eLpNorm f (ENNReal.ofReal (2 * harnackKappa d)) μ ^ (2 / 3 : ℝ) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hk := harnackKappa_gt_one (d := d) (by linarith only [hd'])
  have he : (1 / 3 : ℝ) / 2 + (2 / 3) / (2 * harnackKappa d) =
      (2 * (d : ℝ) / ((d : ℝ) - 1))⁻¹ := by
    rw [inv_div]
    simpa only [div_eq_mul_inv, one_mul] using (harnack_interp_E (by linarith only [hd'] : (3 : ℝ) / 2 < d)).symm
  simpa only [ENNReal.ofReal_ofNat] using
    eLpNorm_interpolate hf (p := 2) (q := 2 * harnackKappa d) (by norm_num) (mul_pos (by norm_num) (zero_lt_one.trans hk))
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num) he

/-- The ordinary interpolation of Section 9 of an earlier version, between exponents `2` and `2*`. -/
theorem ordinary_interpolation {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    {d : ℕ} (hd : 3 ≤ d) :
    eLpNorm f (ENNReal.ofReal (2 * d / ((d : ℝ) - 1))) μ ≤
      eLpNorm f 2 μ ^ (1 / 2 : ℝ) *
        eLpNorm f (ENNReal.ofReal (sobolevConjugate d 2)) μ ^ (1 / 2 : ℝ) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hstar : 0 < sobolevConjugate d 2 :=
    sobolevConjugate_pos (by norm_num) (by linarith)
  have he : (1 / 2 : ℝ) / 2 + (1 / 2) / sobolevConjugate d 2 =
      (2 * (d : ℝ) / ((d : ℝ) - 1))⁻¹ := by
    rw [sobolevConjugate, inv_div]
    field_simp
    ring
  simpa only [ENNReal.ofReal_ofNat] using
    eLpNorm_interpolate hf (p := 2) (q := sobolevConjugate d 2) (by norm_num) hstar
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) he

/-- Hölder's inequality with drift exponent 2d and target exponent two,
as used in Section 9 of an earlier version. -/
theorem drift_product_norm_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g f : α → ℝ} (hg : AEStronglyMeasurable g μ)
    (hf : AEStronglyMeasurable f μ) {d : ℕ} (hd : 3 ≤ d) :
    eLpNorm (fun x => g x * f x) 2 μ ≤
      eLpNorm g (ENNReal.ofReal (2 * d)) μ *
        eLpNorm f (ENNReal.ofReal (2 * d / ((d : ℝ) - 1))) μ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hH : Real.HolderTriple (2 * d) (2 * d / ((d : ℝ) - 1)) 2 := by
    have hd₀ : (0 : ℝ) < d := by linarith
    have hd₁ : 0 < (d : ℝ) - 1 := by linarith
    refine ⟨?_, mul_pos (by norm_num) hd₀, div_pos (mul_pos (by norm_num) hd₀) hd₁⟩
    rw [inv_div]
    field_simp
    ring
  let : ENNReal.HolderTriple (ENNReal.ofReal (2 * d))
      (ENNReal.ofReal (2 * d / ((d : ℝ) - 1))) 2 := by
    simpa only [ENNReal.ofReal_ofNat] using hH.ennrealOfReal
  exact eLpNorm_smul_le_mul_eLpNorm hg hf

/-- The exterior drift piece in Section 9 of an earlier version, with the dimensional exterior
coercivity factor included in the bound on the normalized drift. -/
theorem exterior_drift_product_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {d : ℕ} (hd : 3 ≤ d)
    {X Y S b : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hS : 0 ≤ S) (hb : 0 ≤ b)
    (hD : eLpNorm g (ENNReal.ofReal (2 * d)) μ ≤ ENNReal.ofReal b)
    (h₂ : eLpNorm f 2 μ ≤ ENNReal.ofReal Y)
    (hκ : eLpNorm f (ENNReal.ofReal (2 * harnackKappa d)) μ ≤ ENNReal.ofReal (S * Real.sqrt X)) :
    eLpNorm (fun x => g x * f x) 2 μ ^ (2 : ℝ) ≤
      ENNReal.ofReal (S ^ (4 / 3 : ℝ) * b ^ 2 * X ^ (2 / 3 : ℝ) * Y ^ (2 / 3 : ℝ)) := by
  have hnorm := (drift_product_norm_le hg hf hd).trans
    (mul_le_mul' hD ((exterior_interpolation hf hd).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow h₂ (by norm_num))
        (ENNReal.rpow_le_rpow hκ (by norm_num)))))
  have hsX := mul_nonneg hS (Real.sqrt_nonneg X)
  rw [ENNReal.ofReal_rpow_of_nonneg hY (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hsX (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hY _), ← ENNReal.ofReal_mul hb] at hnorm
  have hsq := ENNReal.rpow_le_rpow hnorm (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at hsq
  refine hsq.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.rpow_two, mul_pow, mul_pow,
    ← Real.rpow_mul_natCast hY, ← Real.rpow_mul_natCast hsX, Nat.cast_ofNat,
    show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num,
    show (2 / 3 : ℝ) * 2 = 4 / 3 by norm_num,
    Real.mul_rpow hS (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hX,
    show (1 / 2 : ℝ) * (4 / 3) = 2 / 3 by norm_num]
  ring

private theorem ordinary_drift_product_sq_of_norms {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {d : ℕ} (hd : 3 ≤ d)
    {Y Z b : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hb : 0 ≤ b)
    (hD : eLpNorm g (ENNReal.ofReal (2 * d)) μ ≤ ENNReal.ofReal b)
    (h₂ : eLpNorm f 2 μ ≤ ENNReal.ofReal Y)
    (hstar : eLpNorm f (ENNReal.ofReal (PDE.sobolevConjugate d 2)) μ ≤ ENNReal.ofReal Z) :
    eLpNorm (fun x => g x * f x) 2 μ ^ (2 : ℝ) ≤ ENNReal.ofReal (b ^ 2 * Y * Z) := by
  have hnorm := (drift_product_norm_le hg hf hd).trans
    (mul_le_mul' hD ((ordinary_interpolation hf hd).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow h₂ (by norm_num))
        (ENNReal.rpow_le_rpow hstar (by norm_num)))))
  rw [ENNReal.ofReal_rpow_of_nonneg hY (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hZ (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hY _), ← ENNReal.ofReal_mul hb] at hnorm
  have hsq := ENNReal.rpow_le_rpow hnorm (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at hsq
  refine hsq.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.rpow_two, mul_pow, mul_pow,
    ← Real.rpow_mul_natCast hY, ← Real.rpow_mul_natCast hZ, Nat.cast_ofNat,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
  ring

/-- The interior drift piece in Section 9 of an earlier version. The factor
(λ^{(1+κ)/4}) in the drift norm cancels the two floor losses. -/
theorem interior_drift_product_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {d : ℕ} (hd : 3 ≤ d)
    {X Y S b lam : ℝ} (_hX : 0 ≤ X) (hY : 0 ≤ Y) (hS : 0 ≤ S) (hb : 0 ≤ b) (hlam : 0 < lam)
    (hD : eLpNorm g (ENNReal.ofReal (2 * d)) μ ≤
      ENNReal.ofReal (lam ^ ((1 + harnackKappa d) / 4) * b))
    (h₂ : eLpNorm f 2 μ ≤ ENNReal.ofReal (lam ^ (-(harnackKappa d / 2)) * Y))
    (hstar : eLpNorm f (ENNReal.ofReal (PDE.sobolevConjugate d 2)) μ ≤
      ENNReal.ofReal (lam ^ (-(1 / 2 : ℝ)) * (S * Real.sqrt X))) :
    eLpNorm (fun x => g x * f x) 2 μ ^ (2 : ℝ) ≤ ENNReal.ofReal (S * b ^ 2 * Real.sqrt X * Y) := by
  refine (ordinary_drift_product_sq_of_norms hf hg hd (by positivity) (by positivity)
      (by positivity) hD h₂ hstar).trans_eq (congrArg ENNReal.ofReal ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast hlam.le, Nat.cast_ofNat]
  have hcancel : lam ^ (((1 + harnackKappa d) / 4) * 2) *
      lam ^ (-(harnackKappa d / 2)) * lam ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hlam, ← Real.rpow_add hlam,
      show ((1 + harnackKappa d) / 4) * 2 + -(harnackKappa d / 2) + -(1 / 2 : ℝ) = 0 by ring,
      Real.rpow_zero]
  calc
    _ = (lam ^ (((1 + harnackKappa d) / 4) * 2) * lam ^ (-(harnackKappa d / 2)) *
      lam ^ (-(1 / 2 : ℝ))) * (S * b ^ 2 * Real.sqrt X * Y) := by ring
    _ = _ := by rw [hcancel, one_mul]

end IsotropicDrift.Foundations.HarnackCore

end
