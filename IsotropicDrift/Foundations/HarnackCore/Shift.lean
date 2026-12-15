/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import IsotropicDrift.Foundations.Truncation.WeightedNorm
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Adding a positive constant to the solution

Flux preservation and drift control in Section 9 of an earlier version.
-/

public section

open PDE Set MeasureTheory Matrix
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open RoughDrift Truncation

variable {d : ℕ} {U : Set (Vec d)} {h : Vec d → ℝ} {b : Vec d → Vec d} {ε : ℝ}

/-- The drift (b_ε=(h/(h+ε))b) of Section 9 of an earlier version. -/
@[expose] noncomputable def regularizedDrift (h : Vec d → ℝ) (b : Vec d → Vec d)
    (ε : ℝ) (x : Vec d) : Vec d :=
  (h x / (h x + ε)) • b x

/-- The flux in Section 9 of an earlier version) is unchanged almost everywhere. -/
theorem regularized_flux_ae_eq (hpos : ∀ᵐ x ∂volume.restrict U, 0 ≤ h x) (hε : 0 < ε)
    (a : Vec d → Mat d) (g : Vec d → Vec d) :
    (fun x => matVecMul (a x).transpose (g x) + (h x + ε) • regularizedDrift h b ε x) =ᵐ[
      volume.restrict U] (fun x => matVecMul (a x).transpose (g x) + h x • b x) := by
  filter_upwards [hpos] with x hx
  have he : (h x + ε) * (h x / (h x + ε)) = h x := by
    rw [mul_comm, div_mul_cancel₀ _ (add_pos_of_nonneg_of_pos hx hε).ne']
  simp only [regularizedDrift, smul_smul, he]

private theorem abs_shift_factor_le_one {z ε : ℝ} (hz : 0 ≤ z) (hε : 0 < ε) :
    |z / (z + ε)| ≤ 1 := by
  have hp := add_pos_of_nonneg_of_pos hz hε
  rw [abs_of_nonneg (div_nonneg hz hp.le), div_le_one hp]
  linarith only [hε]

private theorem fluxMagnitude_smul (a : Mat d) (v : Vec d) (t : ℝ) :
    fluxMagnitude a (t • v) = |t| * fluxMagnitude a v := by
  let s := (symmPart a)⁻¹
  change Real.sqrt (vecDot (t • v) (matVecMul s (t • v))) =
    |t| * Real.sqrt (vecDot v (matVecMul s v))
  show Real.sqrt ((t • v) ⬝ᵥ (s *ᵥ (t • v))) = |t| * Real.sqrt (v ⬝ᵥ (s *ᵥ v))
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The shifted drift still lies in `L^{2d}` and its Euclidean magnitude decreases
pointwise a.e., as used in Section 9 of an earlier version. -/
theorem memDriftLpOn_regularized (hh : AEMeasurable h (volume.restrict U))
    (hpos : ∀ᵐ x ∂volume.restrict U, 0 ≤ h x) (hε : 0 < ε) (hb : MemDriftLpOn U b) :
    MemDriftLpOn U (regularizedDrift h b ε) := by
  have hbm : AEStronglyMeasurable (regularizedDrift h b ε) (volume.restrict U) :=
    (hh.div (hh.add_const ε)).aestronglyMeasurable.smul hb.1
  refine ⟨hbm, hb.2.mono (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hbm) ?_⟩
  filter_upwards [hpos] with x hx
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
    regularizedDrift, vecEuclideanNorm_smul]
  exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (abs_shift_factor_le_one hx hε)

/-- The dual flux magnitude decreases in every raw norm after the positive shift,
as used on the two restricted sets in Section 9 of an earlier version. -/
theorem eLpNorm_fluxMagnitude_regularized_le {μ : Measure (Vec d)} {p : ℝ≥0∞}
    (hpos : ∀ᵐ x ∂μ, 0 ≤ h x) (hε : 0 < ε) (A : Vec d → Mat d)
    (hm : AEStronglyMeasurable (fun x => fluxMagnitude (A x) (regularizedDrift h b ε x)) μ) :
    eLpNorm (fun x => fluxMagnitude (A x) (regularizedDrift h b ε x)) p μ ≤
      eLpNorm (fun x => fluxMagnitude (A x) (b x)) p μ := by
  apply eLpNorm_mono_ae hm
  filter_upwards [hpos] with x hx
  have hn (v : Vec d) : 0 ≤ fluxMagnitude (A x) v := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (hn _), Real.norm_of_nonneg (hn _), regularizedDrift, fluxMagnitude_smul]
  exact mul_le_of_le_one_left (hn _) (abs_shift_factor_le_one hx hε)

/-- Neither of the two drift norms in Section 9 of an earlier version) increases under the
regularization. The norms here have the volume normalization of `t.harnack`. -/
theorem regularized_drift_norms_le {E : Set (Vec d)} (hE : MeasurableSet E) (hU : MeasurableSet U)
    (hh : AEMeasurable h (volume.restrict U)) (hpos : ∀ᵐ x ∂volume.restrict U, 0 ≤ h x)
    (hε : 0 < ε) (hb : MemDriftLpOn U b) (a : Vec d → Mat d)
    (hA : AEMeasurable a (volume.restrict U)) {lam : ℝ} (hlam : 0 < lam)
    (hEll : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) :
    let p := (2 * d : ℕ)
    avgLpNorm p U (E.indicator fun x => vecEuclideanNorm (regularizedDrift h b ε x)) ≤
      avgLpNorm p U (E.indicator fun x => vecEuclideanNorm (b x)) ∧
    avgLpNorm p U ((U \ E).indicator fun x => fluxMagnitude (a x) (regularizedDrift h b ε x)) ≤
      avgLpNorm p U ((U \ E).indicator fun x => fluxMagnitude (a x) (b x)) := by
  intro p
  have hbε := memDriftLpOn_regularized hh hpos hε hb
  have hfε := memLp_fluxMagnitude hlam hA hbε.1 hbε.2 hEll
  have hnorm (S : Set (Vec d)) (hS : MeasurableSet S) {f g : Vec d → ℝ}
      (hf : AEStronglyMeasurable f (volume.restrict U))
      (hle : ∀ᵐ x ∂volume.restrict U, ‖f x‖ ≤ ‖g x‖) :
      avgLpNorm p U (S.indicator f) ≤ avgLpNorm p U (S.indicator g) := by
    apply eLpNorm_mono_ae ((hf.indicator hS).smul_measure _)
    apply Measure.ae_smul_measure _ _
    filter_upwards [hle] with x hx
    by_cases hs : x ∈ S
    · simpa only [indicator_of_mem hs] using hx
    · simp only [indicator_of_notMem hs]
      exact le_rfl
  refine ⟨hnorm E hE hbε.2.aestronglyMeasurable ?_,
    hnorm (U \ E) (hU.diff hE) hfε.aestronglyMeasurable ?_⟩
  · filter_upwards [hpos] with x hx
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
      regularizedDrift, vecEuclideanNorm_smul]
    exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (abs_shift_factor_le_one hx hε)
  · filter_upwards [hpos] with x hx
    have hn (v : Vec d) : 0 ≤ fluxMagnitude (a x) v := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg (hn _), Real.norm_of_nonneg (hn _), regularizedDrift, fluxMagnitude_smul]
    exact mul_le_of_le_one_left (hn _) (abs_shift_factor_le_one hx hε)

end IsotropicDrift.Foundations.HarnackCore

end
