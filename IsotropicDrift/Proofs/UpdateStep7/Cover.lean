/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import PDEFoundation.Measure.NormalizedLp
import IsotropicDrift.Foundations.DriftLimit.CubeTiling

/-!
# `p.update`, Step 7: norms on a finite cover and normalized norms (Section 11)

The summation of `q`-th powers over a finite almost-everywhere cover, for a finite exponent
`q ≠ 0`, and the relation between the normalized and the plain norm on a set.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction.UpdateStep7


variable {d : ℕ}

private theorem lintegral_rpow_eq_eLpNorm_toReal {ν : Measure (Vec d)} {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hqt : q ≠ ⊤) {f : Vec d → ℝ} (hf : AEStronglyMeasurable f ν) :
    (∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂ν) = eLpNorm f q ν ^ q.toReal := by
  rw [eLpNorm_eq_eLpNorm' hq0 hqt hf]
  exact lintegral_rpow_enorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hq0 hqt)

/-- A finite cover up to null sets costs the `q`-th root of its size (finite `q ≠ 0`). -/
theorem eLpNorm_le_of_finite_cover {ι : Type*} [Fintype ι] {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hqt : q ≠ ⊤) {f : Vec d → ℝ} {μ : Measure (Vec d)} (hf : AEStronglyMeasurable f μ)
    {D : Set (Vec d)} {U : ι → Set (Vec d)} (hcover : D ≤ᵐ[μ] ⋃ i, U i)
    {B : ℝ≥0∞} (hB : ∀ i, eLpNorm f q (μ.restrict (U i)) ≤ B) :
    eLpNorm f q (μ.restrict D) ≤ ((Fintype.card ι : ℕ) : ℝ≥0∞) ^ (q.toReal)⁻¹ * B := by
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have h := calc
    (∫⁻ x in D, ‖f x‖ₑ ^ q.toReal ∂μ) ≤
        ∫⁻ x in ⋃ i, U i, ‖f x‖ₑ ^ q.toReal ∂μ :=
      lintegral_mono' (Measure.restrict_mono_ae hcover) le_rfl
    _ ≤ ∑' i, ∫⁻ x in U i, ‖f x‖ₑ ^ q.toReal ∂μ := lintegral_iUnion_le U _
    _ ≤ ∑' _ : ι, B ^ q.toReal := by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [lintegral_rpow_eq_eLpNorm_toReal hq0 hqt hf.restrict]
      exact ENNReal.rpow_le_rpow (hB i) hq'.le
    _ = ((Fintype.card ι : ℕ) : ℝ≥0∞) * B ^ q.toReal := by
      rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [lintegral_rpow_eq_eLpNorm_toReal hq0 hqt hf.restrict] at h
  have h' := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hq'.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq'.le),
    ENNReal.rpow_rpow_inv hq'.ne', ENNReal.rpow_rpow_inv hq'.ne'] at h'
  exact h'

/-- The plain norm on a set of positive finite volume is the normalized norm times
`volume^{1/q}`. -/
theorem eLpNorm_restrict_eq_mul_avgLpNorm (q : ℝ≥0∞) {U : Set (Vec d)}
    (hpos : 0 < volume U) (htop : volume U < ⊤) (f : Vec d → ℝ) :
    eLpNorm f q (volume.restrict U) = volume U ^ (1 / q).toReal * avgLpNorm q U f :=
  eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hpos htop q f

/-- On a cube of side `s`, the plain `L^{2d}` norm is `√s` times the normalized one. -/
theorem eLpNorm_cube_eq (hd : 0 < d) (c : Vec d) {s : ℝ} (hs : 0 < s) (f : Vec d → ℝ) :
    eLpNorm f (2 * d : ℕ) (volume.restrict (cube c s)) =
      ENNReal.ofReal (Real.sqrt s) * avgLpNorm (2 * d : ℕ) (cube c s) f := by
  have hpos : 0 < volume (cube c s) := by
    rw [DriftLimit.volume_cube]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hs) _
  have htop : volume (cube c s) < ⊤ := by
    rw [DriftLimit.volume_cube]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  rw [eLpNorm_restrict_eq_mul_avgLpNorm _ hpos htop]
  have h1 : (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal = (2 * (d : ℝ))⁻¹ := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast
    rfl
  rw [h1, DriftLimit.volume_cube_rpow hd c hs, Real.sqrt_eq_rpow]

end IsotropicDrift.Construction.UpdateStep7

end
