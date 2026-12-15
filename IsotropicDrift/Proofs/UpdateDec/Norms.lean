/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# `hdec`: the exponent `2d` and `L^{2d}` norms as lintegrals

For a nonnegative real function, the `2d`-th power of its `L^{2d}` norm is the lintegral of the
`2d`-th power (`dec_lintegral_eq_pow`), and a bound on the lintegral gives a bound on the norm
(`dec_eLpNorm_le_of_lintegral`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}

/-- The exponent `2d` as a real number. -/
theorem dec_toReal_exponent (d : ℕ) : (((2 * d : ℕ) : ℝ≥0∞)).toReal = ((2 * d : ℕ) : ℝ) :=
  ENNReal.toReal_natCast _

/-- `∫ f^{2d} = ‖f‖_{L^{2d}}^{2d}` for a nonnegative a.e. strongly measurable `f`. -/
theorem dec_lintegral_eq_pow (hd : 0 < d) {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ^ ((2 * d : ℕ) : ℝ) ∂μ =
      eLpNorm f ((2 * d : ℕ) : ℝ≥0∞) μ ^ ((2 * d : ℕ) : ℝ) := by
  have hq : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide) hd
  have hp0 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.mul_pos (by decide) hd).ne'
  have hpt : ((2 * d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ∫⁻ x, ENNReal.ofReal (f x) ^ ((2 * d : ℕ) : ℝ) ∂μ
      = ∫⁻ x, ‖f x‖ₑ ^ ((2 * d : ℕ) : ℝ) ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [Real.enorm_eq_ofReal (hf0 x)]
    _ = eLpNorm' f ((2 * d : ℕ) : ℝ) μ ^ ((2 * d : ℕ) : ℝ) :=
        lintegral_rpow_enorm_eq_rpow_eLpNorm' hq
    _ = eLpNorm f ((2 * d : ℕ) : ℝ≥0∞) μ ^ ((2 * d : ℕ) : ℝ) := by
        rw [eLpNorm_eq_eLpNorm' hp0 hpt hf, dec_toReal_exponent]

/-- A bound on `∫ f^{2d}` by a `2d`-th power gives the bound on the norm. -/
theorem dec_eLpNorm_le_of_lintegral (hd : 0 < d) {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ x, 0 ≤ f x) {A : ℝ≥0∞}
    (h : ∫⁻ x, ENNReal.ofReal (f x) ^ ((2 * d : ℕ) : ℝ) ∂μ ≤ A ^ ((2 * d : ℕ) : ℝ)) :
    eLpNorm f ((2 * d : ℕ) : ℝ≥0∞) μ ≤ A := by
  have hq : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide) hd
  rw [dec_lintegral_eq_pow hd hf hf0] at h
  exact (ENNReal.rpow_le_rpow_iff hq).mp h

/-- The converse: the `2d`-th power of the norm is the lintegral. -/
theorem dec_lintegral_le_of_eLpNorm (hd : 0 < d) {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ x, 0 ≤ f x) {A : ℝ≥0∞} (h : eLpNorm f ((2 * d : ℕ) : ℝ≥0∞) μ ≤ A) :
    ∫⁻ x, ENNReal.ofReal (f x) ^ ((2 * d : ℕ) : ℝ) ∂μ ≤ A ^ ((2 * d : ℕ) : ℝ) := by
  have hq : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide) hd
  rw [dec_lintegral_eq_pow hd hf hf0]
  exact ENNReal.rpow_le_rpow h hq.le

end IsotropicDrift.Construction

end
