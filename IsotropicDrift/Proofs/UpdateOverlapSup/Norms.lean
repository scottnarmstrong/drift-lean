/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Hierarchy.Volume
import PDEFoundation.Measure.LpPower
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Volume-normalized norms of the supremum bound

Conversions between the plain `L^p` norm and the volume-normalized norm `L̲^p` used when passing
between the Caccioppoli estimate (an integral), `t.gradient` (normalized), `p.extension` (plain) and
Morrey's inequality (normalized) in Section 11.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- A normalized norm of an `L^p` function is finite. -/
theorem ovSup_avg_ne_top {S : Set (Vec d)} (hS0 : volume S ≠ 0) (hSt : volume S ≠ ∞) {p : ℝ≥0∞}
    {f : Vec d → ℝ} (hf : MemLp f p (volume.restrict S)) : avgLpNorm p S f ≠ ∞ := by
  rw [Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm p hSt]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.inv_ne_top.mpr hS0)) hf.eLpNorm_ne_top

/-- The square of the normalized `L²` norm is the normalized integral of the square. -/
theorem ovSup_avg_two_sq {S : Set (Vec d)} (hSt : volume S ≠ ∞)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict S)) :
    avgLpNorm 2 S f ^ 2 = (volume S)⁻¹ * ENNReal.ofReal (∫ x in S, f x ^ 2) := by
  rw [Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm 2 hSt, mul_pow]
  have h1 : ((volume S)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal) ^ 2 = (volume S)⁻¹ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  have h2 : eLpNorm f 2 (volume.restrict S) ^ 2 = ENNReal.ofReal (∫ x in S, f x ^ 2) := by
    have h := toReal_eLpNorm_two_sq_eq_integral_sq hf
    rw [← h, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  rw [h1, h2]

/-- The square of the normalized `L²` norm as a normalized lower integral. -/
theorem ovSup_avg_two_sq_lintegral {S : Set (Vec d)} (hSt : volume S ≠ ∞) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict S)) :
    avgLpNorm 2 S f ^ 2 = (volume S)⁻¹ * ∫⁻ x in S, ‖f x‖ₑ ^ 2 := by
  rw [Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm 2 hSt, mul_pow]
  have h1 : ((volume S)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal) ^ 2 = (volume S)⁻¹ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  have h2 : eLpNorm f 2 (volume.restrict S) ^ 2 = ∫⁻ x in S, ‖f x‖ₑ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero (by simp) hf]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp only [Nat.cast_ofNat, one_div]
    rw [show (2⁻¹ : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr fun x => ENNReal.rpow_two _
  rw [h1, h2]

/-- The same for a vector field. -/
theorem ovSup_vecAvg_two_sq {S : Set (Vec d)} (hSt : volume S ≠ ∞)
    {G : Vec d → Vec d} (hG : VecMemLp 2 S G) :
    vecAvgLpNorm 2 S G ^ 2 = (volume S)⁻¹ * ENNReal.ofReal (∫ x in S, vecNormSq (G x)) := by
  have hm : MemLp (fun x => vecEuclideanNorm (G x)) 2 (volume.restrict S) :=
    GradMemLpOn.memLp_vecEuclideanNorm (show GradMemLpOn S 2 G from hG)
  unfold vecAvgLpNorm
  rw [ovSup_avg_two_sq hSt hm]
  simp only [vecEuclideanNorm_sq]

/-- The integral of the square of an indicator. -/
theorem ovSup_integral_indicator_sq {S B : Set (Vec d)} (hS : MeasurableSet S) (f : Vec d → ℝ) :
    ∫ x in B, (S.indicator f x) ^ 2 = ∫ x in S ∩ B, f x ^ 2 := by
  have : (fun x => (S.indicator f x) ^ 2) = S.indicator (fun x => f x ^ 2) := by
    funext x
    by_cases hx : x ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [this, integral_indicator hS, Measure.restrict_restrict hS]

/-- The integral of `|1_S G|²`. -/
theorem ovSup_integral_vecIndicator {S B : Set (Vec d)} (hS : MeasurableSet S) (G : Vec d → Vec d) :
    ∫ x in B, vecNormSq (vecIndicator S G x) = ∫ x in S ∩ B, vecNormSq (G x) := by
  have : (fun x => vecNormSq (vecIndicator S G x)) = S.indicator (fun x => vecNormSq (G x)) := by
    funext x
    by_cases hx : x ∈ S
    · simp [vecIndicator, hx, Set.indicator_of_mem]
    · simp [vecIndicator, hx, Set.indicator_of_notMem, vecNormSq, vecDot]
  rw [this, integral_indicator hS, Measure.restrict_restrict hS]

/-- A vector field cut off by a measurable set stays in `L^p`. -/
theorem ovSup_vecMemLp_indicator {S B : Set (Vec d)} (hS : MeasurableSet S) {p : ℝ≥0∞}
    {G : Vec d → Vec d} (hG : VecMemLp p B G) : VecMemLp p B (vecIndicator S G) := by
  intro i
  have : (fun x => vecIndicator S G x i) = S.indicator (fun x => G x i) := by
    funext x
    by_cases hx : x ∈ S <;> simp [vecIndicator, hx, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [this]
  exact (hG i).indicator hS

end IsotropicDrift.UpdateOverlap

end
