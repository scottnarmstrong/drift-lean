/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Construction.KitFill
import IsotropicDrift.Proofs.GaugeSensClose.NormTransfer
import PDEFoundation.Sobolev.Mean
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Comparisons of normalized and unnormalized norms

Elementary facts used in Section 12: normalized norms do not see null sets, localizing
does not increase a normalized norm, and the unnormalized `L²` norm is at most `|Q|^{1/2}` times the
normalized `L^{4d}` norm.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Null modifications of the localizing set do not change a normalized norm. -/
theorem avgLpNorm_indicator_congr_set {Q S T : Set (Vec d)} (h : S =ᵐ[volume] T) (t : ℝ≥0∞)
    (f : Vec d → ℝ) : avgLpNorm t Q (S.indicator f) = avgLpNorm t Q (T.indicator f) := by
  unfold avgLpNorm
  refine eLpNorm_congr_ae ?_
  have h1 : volume.restrict Q ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  exact (h1.smul_left _).ae_le (indicator_ae_eq_of_ae_eq_set h)

/-- Localizing does not increase a normalized norm. -/
theorem avgLpNorm_indicator_le {Q S : Set (Vec d)} (hS : MeasurableSet S) (t : ℝ≥0∞)
    (f : Vec d → ℝ) : avgLpNorm t Q (S.indicator f) ≤ avgLpNorm t Q f :=
  eLpNorm_indicator_le f hS

/-- The unnormalized `L²` norm is at most `|Q|^{1/2}` times the normalized `L^{4d}` norm. -/
theorem eLpNorm_two_le_avgLpNorm_four (hd : 3 ≤ d) {Q : Set (Vec d)} (hQ0 : volume Q ≠ 0)
    (hfin : volume Q ≠ ⊤) {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Q)) :
    eLpNorm f 2 (volume.restrict Q) ≤
      ENNReal.ofReal (volume.real Q ^ (1 / 2 : ℝ)) * avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q f := by
  have hpos : 0 < volume Q := pos_iff_ne_zero.mpr hQ0
  have : IsProbabilityMeasure ((volume Q)⁻¹ • volume.restrict Q) :=
    isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hpos hfin.lt_top
  have hfμ : AEStronglyMeasurable f ((volume Q)⁻¹ • volume.restrict Q) :=
    hf.mono_ac (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have h24 : eLpNorm f 2 ((volume Q)⁻¹ • volume.restrict Q) ≤
      avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q f :=
    eLpNorm_le_eLpNorm_of_exponent_le (by
      have : ((2 : ℕ) : ℝ≥0∞) ≤ ((4 * d : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (show 2 ≤ 4 * d by omega)
      simpa using this)
  have h2 : avgLpNorm 2 Q f = ((volume Q)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal) •
      eLpNorm f 2 (volume.restrict Q) := avgLpNorm_eq_smul_eLpNorm (by norm_num) hf
  have hexp : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
    norm_num [ENNReal.toReal_inv]
  rw [hexp, ENNReal.inv_rpow, smul_eq_mul] at h2
  have hV0 : volume Q ^ (1 / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos hpos hfin).ne'
  have hVt : volume Q ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
  have hVr : ENNReal.ofReal (volume.real Q ^ (1 / 2 : ℝ)) = volume Q ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num)]
    simp only [measureReal_def, ENNReal.ofReal_toReal hfin]
  have he : eLpNorm f 2 (volume.restrict Q) =
      volume Q ^ (1 / 2 : ℝ) * avgLpNorm 2 Q f := by
    rw [h2, ← mul_assoc, ENNReal.mul_inv_cancel hV0 hVt, one_mul]
  rw [hVr, he]
  exact mul_le_mul_right h24 _

end IsotropicDrift.Construction

end
