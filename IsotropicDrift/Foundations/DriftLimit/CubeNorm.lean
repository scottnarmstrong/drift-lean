/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import PDEFoundation.Geometry.EuclideanBall.Topology
import PDEFoundation.Measure.NormalizedLp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Spatial norms for the drift increments
(the measurability argument for section norms).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.DriftLimit

variable {d : ℕ}

theorem exponent_one_le (hd : 0 < d) : (1 : ℝ≥0∞) ≤ (2 * d : ℕ) := by
  exact_mod_cast (show 1 ≤ 2 * d by omega)

theorem measurable_eLpNorm_sections {Ω : Type*} [MeasurableSpace Ω]
    {v : Ω → PDE.Vec d → ℝ} (hv : Measurable (Function.uncurry v))
    (μ : Measure (PDE.Vec d)) [SFinite μ] {p : ℝ≥0∞} (h0 : p ≠ 0) (hTop : p ≠ ⊤) :
    Measurable (fun ω => eLpNorm (v ω) p μ) := by
  have h (ω : Ω) : AEStronglyMeasurable (v ω) μ :=
    (hv.comp measurable_prodMk_left).aestronglyMeasurable
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 hTop (h _)]
  exact ((hv.enorm.pow_const p.toReal).lintegral_prod_right').pow_const _

theorem measurable_avgLpNorm_sections {Ω : Type*} [MeasurableSpace Ω]
    {v : Ω → PDE.Vec d → ℝ} (hv : Measurable (Function.uncurry v))
    (hd : 0 < d) (U : Set (PDE.Vec d)) :
    Measurable (fun ω => avgLpNorm (2 * d : ℕ) U (v ω)) := by
  exact measurable_eLpNorm_sections hv _ (exponent_ne_zero hd) (ENNReal.natCast_ne_top _)

theorem measurable_increment {Ω : Type*} [MeasurableSpace Ω]
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    (hbs : ∀ m, Measurable (Function.uncurry (bs m))) (m : ℕ) :
    Measurable (Function.uncurry (increment bs m)) := by
  cases m with
  | zero => exact hbs 0
  | succ m => exact (hbs (m + 1)).sub (hbs m)

theorem restrict_eLpNorm_cube_eq (hd : 0 < d) (x : PDE.Vec d) {R : ℝ} (hR : 0 < R)
    (f : PDE.Vec d → ℝ) :
    eLpNorm f (2 * d : ℕ) (volume.restrict (cube x R)) =
      ENNReal.ofReal (R ^ (1 / 2 : ℝ)) * avgLpNorm (2 * d : ℕ) (cube x R) f := by
  have hpos : 0 < volume (cube x R) := by
    rw [volume_cube]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hR) _
  have hfin : volume (cube x R) < ⊤ := by
    rw [volume_cube]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have h := PDE.eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hpos hfin (2 * d : ℕ) f
  change _ = volume (cube x R) ^ (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal * _ at h
  rw [one_div, ENNReal.toReal_inv, exponent_toReal, volume_cube_rpow hd x hR] at h
  exact h

theorem avgLpNorm_cube_le (hd : 0 < d) (x : PDE.Vec d) {R S : ℝ}
    (hR : 0 < R) (hRS : R ≤ S) (f : PDE.Vec d → ℝ) :
    avgLpNorm (2 * d : ℕ) (cube x R) f ≤
      ENNReal.ofReal ((S / R) ^ (1 / 2 : ℝ)) * avgLpNorm (2 * d : ℕ) (cube x S) f := by
  have hS := hR.trans_le hRS
  have h := eLpNorm_mono_measure (p := (2 * d : ℕ)) f
    (Measure.restrict_mono_set volume (cube_subset_cube x hRS))
  rw [restrict_eLpNorm_cube_eq hd x hR, restrict_eLpNorm_cube_eq hd x hS] at h
  have hpos : 0 < ENNReal.ofReal (R ^ (1 / 2 : ℝ)) :=
    ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hR _)
  apply (ENNReal.mul_le_mul_iff_right hpos.ne' ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.mul_rpow hR.le
    (div_nonneg hS.le hR.le), mul_div_cancel₀ _ hR.ne']
  exact h

theorem eLpNorm_vec_le {μ : Measure (PDE.Vec d)} {p : ℝ≥0∞}
    {f : PDE.Vec d → PDE.Vec d} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ≤ eLpNorm (fun x => PDE.vecEuclideanNorm (f x)) p μ :=
  eLpNorm_mono_real hf fun x => PDE.norm_le_vecEuclideanNorm (f x)

theorem eLpNorm_euclidean_le {μ : Measure (PDE.Vec d)} {p : ℝ≥0∞}
    {f : PDE.Vec d → PDE.Vec d} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => PDE.vecEuclideanNorm (f x)) p μ ≤
      ENNReal.ofReal (Real.sqrt d) * eLpNorm f p μ := by
  refine (eLpNorm_mono (PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hf)
    (g := fun x => Real.sqrt d * ‖f x‖) ?_).trans_eq ?_
  · intro x
    rw [Real.norm_of_nonneg (PDE.vecEuclideanNorm_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm _
  · change eLpNorm (Real.sqrt d • fun x => ‖f x‖) p μ = _
    rw [eLpNorm_const_smul, eLpNorm_norm f hf, Real.enorm_of_nonneg (Real.sqrt_nonneg _)]

theorem eLpNorm_euclidean_add_le {μ : Measure (PDE.Vec d)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : PDE.Vec d → PDE.Vec d} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => PDE.vecEuclideanNorm (f x + g x)) p μ ≤
      eLpNorm (fun x => PDE.vecEuclideanNorm (f x)) p μ +
      eLpNorm (fun x => PDE.vecEuclideanNorm (g x)) p μ := by
  refine (eLpNorm_mono_real (PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable
    (hf.add hg)) ?_).trans (eLpNorm_add_le hp)
  intro x
  rw [Real.norm_of_nonneg (PDE.vecEuclideanNorm_nonneg _)]
  exact PDE.vecEuclideanNorm_add_le _ _

end IsotropicDrift.DriftLimit
