/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Construction.KitNotation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space

/-!
# From the volume-normalized `L²` norm to an integral of the square

`e.upd.H` bounds `‖u_{W,p} - p·x‖_{L̲²(W')}`, a volume-normalized norm.
`sq_integral_le_of_avg`: `∫_S f² ≤ |S| a²` if `‖f‖_{L̲²(S)} ≤ a`.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.UpdateStage2

variable {d : ℕ}

/-- The normalized norm of `|f|` is that of `f`. -/
theorem avgLpNorm_abs (S : Set (Vec d)) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict S)) :
    avgLpNorm 2 S (fun x => |f x|) = avgLpNorm 2 S f := by
  unfold avgLpNorm
  have hf' : AEStronglyMeasurable f ((volume S)⁻¹ • volume.restrict S) := hf.smul_measure _
  have hab : AEStronglyMeasurable (fun x => |f x|) ((volume S)⁻¹ • volume.restrict S) := by
    simpa only [Real.norm_eq_abs] using hf'.norm
  exact eLpNorm_congr_norm_ae hab hf' (Filter.Eventually.of_forall fun x => by simp)

/-- The unnormalized `L²` norm is `|S|^{1/2}` times the normalized one. -/
theorem eLpNorm_two_eq_avg {S : Set (Vec d)} (h0 : volume S ≠ 0) (ht : volume S ≠ ⊤)
    (f : Vec d → ℝ) :
    eLpNorm f 2 (volume.restrict S) = volume S ^ (1 / 2 : ℝ) * avgLpNorm 2 S f := by
  let μ : Measure (Vec d) := (volume S)⁻¹ • volume.restrict S
  have hμ : volume.restrict S = volume S • μ := by
    simp only [μ, smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul]
  have : avgLpNorm 2 S f = eLpNorm f 2 μ := rfl
  rw [this, hμ, eLpNorm_smul_measure_of_ne_zero h0, smul_eq_mul]
  norm_num

/-- **`∫_S f² ≤ |S| a²`** if `‖f‖_{L̲²(S)} ≤ a` (the finite norm forces measurability). -/
theorem sq_integral_le_of_avg {S : Set (Vec d)} (h0 : volume S ≠ 0) (ht : volume S ≠ ⊤)
    {f : Vec d → ℝ} {a : ℝ} (ha0 : 0 ≤ a)
    (ha : avgLpNorm 2 S f ≤ ENNReal.ofReal a) :
    Integrable (fun x => f x ^ 2) (volume.restrict S) ∧
      ∫ x in S, f x ^ 2 ≤ (volume S).toReal * a ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr ht
  have hnorm : eLpNorm f 2 (volume.restrict S) ≤ ENNReal.ofReal (Real.sqrt (volume S).toReal * a) := by
    rw [eLpNorm_two_eq_avg h0 ht, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine mul_le_mul ?_ ha zero_le zero_le
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_toReal ht, ENNReal.ofReal_rpow_of_nonneg
      ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal ht]
  have hlt : eLpNorm f 2 (volume.restrict S) < ⊤ := lt_of_le_of_lt hnorm ENNReal.ofReal_lt_top
  have hmem : MemLp f 2 (volume.restrict S) := hlt
  have hint : Integrable (fun x => f x ^ 2) (volume.restrict S) := hmem.integrable_sq
  refine ⟨hint, ?_⟩
  have hn := hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  have he : (∫ x, ‖f x‖ ^ (2 : ℝ≥0∞).toReal ∂(volume.restrict S)) = ∫ x in S, f x ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [he, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at hn
  rw [hn] at hnorm
  have hY : 0 ≤ Real.sqrt (volume S).toReal * a := mul_nonneg (Real.sqrt_nonneg _) ha0
  have h3 := (ENNReal.ofReal_le_ofReal_iff hY).mp hnorm
  have h4 := (Real.sqrt_le_left hY).mp h3
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg] at h4
  exact h4

/-- **`∫_S |Y|² ≤ a²`** if `‖Y‖_{L²(S)} ≤ a` (unnormalized norm of a vector field); the finite
norm forces integrability of `|Y|²`. -/
theorem sq_integral_le_of_vecLpNorm {S : Set (Vec d)} {Y : Vec d → Vec d} {a : ℝ} (ha0 : 0 ≤ a)
    (hY : IsotropicDrift.Construction.vecLpNorm 2 S Y ≤ ENNReal.ofReal a) :
    Integrable (fun x => vecNormSq (Y x)) (volume.restrict S) ∧
      ∫ x in S, vecNormSq (Y x) ≤ a ^ 2 := by
  have hlt : eLpNorm (fun x => vecEuclideanNorm (Y x)) 2 (volume.restrict S) < ⊤ :=
    lt_of_le_of_lt hY ENNReal.ofReal_lt_top
  have hmem : MemLp (fun x => vecEuclideanNorm (Y x)) 2 (volume.restrict S) := hlt
  have hsq : ∀ x, vecEuclideanNorm (Y x) ^ 2 = vecNormSq (Y x) := fun x => by
    rw [vecEuclideanNorm, Real.sq_sqrt (vecNormSq_nonneg _)]
  have hint : Integrable (fun x => vecNormSq (Y x)) (volume.restrict S) := by
    simpa only [hsq] using hmem.integrable_sq
  refine ⟨hint, ?_⟩
  have hn := hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  have he : (∫ x, ‖vecEuclideanNorm (Y x)‖ ^ (2 : ℝ≥0∞).toReal ∂(volume.restrict S)) =
      ∫ x in S, vecNormSq (Y x) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, hsq]
  rw [he, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at hn
  have hnorm : eLpNorm (fun x => vecEuclideanNorm (Y x)) 2 (volume.restrict S) ≤
      ENNReal.ofReal a := hY
  rw [hn] at hnorm
  have h3 := (ENNReal.ofReal_le_ofReal_iff ha0).mp hnorm
  have h4 := (Real.sqrt_le_left ha0).mp h3
  exact h4

end IsotropicDrift.UpdateStage2

end
