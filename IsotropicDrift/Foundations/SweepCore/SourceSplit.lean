/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Mean
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Splitting the scalar collar source

In Section 8 the piece of the collar source outside the parents is
balanced by a constant density on the set of segment centers. Its
(L^p) norm grows by at most a constant depending on the volume ratio.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE

variable {d : ℕ}

/-- The mass-one density on the segment centers in Section 8. -/
@[expose] noncomputable def sweepCenterDensity (Z : Set (Vec d)) : Vec d → ℝ :=
  Z.indicator (fun _ => (volume Z).toReal⁻¹)

/-- Subtracting the integral against the center density balances the
collar source in Section 8. -/
@[expose] noncomputable def balanceSweepSource (U Z : Set (Vec d)) (g : Vec d → ℝ) :
    Vec d → ℝ :=
  fun x => g x - (∫ y in U, g y) * sweepCenterDensity Z x

/-- The density defined at Section 8 has unit mass on the solve ball. -/
theorem integral_sweepCenterDensity {U Z : Set (Vec d)}
    (hZ : MeasurableSet Z) (hZU : Z ⊆ U) (hZ₀ : 0 < volume Z) (hZt : volume Z < ∞) :
    (∫ x in U, sweepCenterDensity Z x) = 1 := by
  unfold sweepCenterDensity
  rw [integral_indicator hZ, Measure.restrict_restrict hZ, inter_eq_left.mpr hZU, setIntegral_const,
    measureReal_def, smul_eq_mul]
  have hpos := ENNReal.toReal_pos hZ₀.ne' hZt.ne
  exact mul_inv_cancel₀ hpos.ne'

private theorem norm_balance_term {U Z : Set (Vec d)} (hZ : MeasurableSet Z)
    (hU₀ : 0 < volume U) (hUt : volume U < ∞)
    (g : Vec d → ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hgm : AEStronglyMeasurable g (volumeOn U)) :
    let μ := normalizedVolumeOn U
    let A := (volume U).toReal / (volume Z).toReal
    eLpNorm (fun x => (∫ y in U, g y) * sweepCenterDensity Z x) p μ ≤
      ENNReal.ofReal A * eLpNorm g p μ := by
  intro μ A
  let : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hU₀ hUt
  have hne : μ ≠ 0 := normalizedVolumeOn_ne_zero_of_pos_of_lt_top hU₀ hUt
  let a := ∫ y, g y ∂μ
  have ha : (∫ y in U, g y) = (volume U).toReal * a := by
    change (∫ y, g y ∂volumeOn U) = _
    nth_rw 1 [← volume_smul_normalizedVolumeOn_eq_volumeOn hU₀ hUt]
    exact integral_smul_measure _ _
  have hmeas : Measurable (fun x => (∫ y in U, g y) * sweepCenterDensity Z x) :=
    measurable_const.mul (measurable_const.indicator hZ)
  have hA : 0 ≤ A :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hpoint (x : Vec d) : ‖(∫ y in U, g y) * sweepCenterDensity Z x‖ ≤ ‖A * a‖ := by
    unfold sweepCenterDensity
    by_cases hx : x ∈ Z
    · rw [indicator_of_mem hx, ha]
      have he : (volume U).toReal * a * (volume Z).toReal⁻¹ = A * a := by
        dsimp only [A]
        ring
      rw [he]
    · rw [indicator_of_notMem hx, mul_zero, norm_zero]
      exact norm_nonneg _
  calc
    _ ≤ eLpNorm (fun _ => A * a) p μ :=
      eLpNorm_mono_ae hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hpoint)
    _ = ENNReal.ofReal A * ‖a‖ₑ := by
      rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' hne, measure_univ, ENNReal.one_rpow,
        mul_one, enorm_mul, Real.enorm_eq_ofReal hA]
    _ ≤ ENNReal.ofReal A * eLpNorm g 1 μ := by
      apply mul_le_mul_right
      rw [eLpNorm_one_eq_lintegral_enorm]
      · exact enorm_integral_le_lintegral_enorm g
      · exact hgm.smul_measure _
    _ ≤ _ := mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le hp) _

/-- The balanced source has mean zero, the estimate of Section 8 before
multiplication by the collar gradient and the Neumann constant. -/
theorem balanceSweepSource_spec {U Z : Set (Vec d)}
    (hZ : MeasurableSet Z) (hZU : Z ⊆ U) (hZ₀ : 0 < volume Z) (hUt : volume U < ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : Vec d → ℝ} (hg : MemLp g p (volumeOn U)) :
    let A := (volume U).toReal / (volume Z).toReal
    MeanZeroOn U (balanceSweepSource U Z g) ∧
      MemLp (balanceSweepSource U Z g) p (volumeOn U) ∧
      eLpNormOn U p (balanceSweepSource U Z g) ≤
        (1 + ENNReal.ofReal A) * eLpNormOn U p g := by
  intro A
  have hU₀ : 0 < volume U := hZ₀.trans_le (measure_mono hZU)
  have hZt : volume Z < ∞ := (measure_mono hZU).trans_lt hUt
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUt.ne
  have hθ : MemLp (sweepCenterDensity Z) p (volumeOn U) :=
    (memLp_const _).indicator hZ
  let m := ∫ y in U, g y
  have hm : MemLp (fun x => m * sweepCenterDensity Z x) p (volumeOn U) :=
    hθ.const_mul m
  have hB : MemLp (balanceSweepSource U Z g) p (volumeOn U) := hg.sub hm
  refine ⟨?_, hB, ?_⟩
  · unfold MeanZeroOn balanceSweepSource
    rw [integral_sub (hg.integrable hp) (hm.integrable hp), integral_const_mul,
      integral_sweepCenterDensity hZ hZU hZ₀ hZt, mul_one, sub_self]
  · have hbound := norm_balance_term hZ hU₀ hUt g p hp hg.aestronglyMeasurable
    change eLpMeanNormOn U p (fun x => m * sweepCenterDensity Z x) ≤
      ENNReal.ofReal A * eLpMeanNormOn U p g at hbound
    have hraw : eLpNormOn U p (fun x => m * sweepCenterDensity Z x) ≤
        ENNReal.ofReal A * eLpNormOn U p g := by
      rw [eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hU₀ hUt,
        eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hU₀ hUt, ← mul_left_comm]
      exact mul_le_mul_right hbound _
    exact (eLpNorm_sub_le (f := g) (g := fun x => m * sweepCenterDensity Z x) hp).trans
      (by rw [add_mul, one_mul]; exact add_le_add_right hraw _)

end IsotropicDrift.Foundations.SweepCore
