/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.Distribution

/-! # Newtonian kernel mass on sets

Section 16 of an earlier version. The near part is bounded by the full
round-ball integral and the far part by the pointwise Newtonian profile.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE

noncomputable section

variable {d : ℕ}

/-- The Newtonian fundamental solution is nonnegative in the physical dimensions. -/
theorem fundamental_nonneg (hd : 3 ≤ d) (x : Vec d) : 0 ≤ fundamental x := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  unfold fundamental
  exact mul_nonneg (div_nonneg newtonConst_nonneg (by linarith))
    (Real.rpow_nonneg (vecNormSq_nonneg _) _)

/-- A translated fundamental solution is integrable on every ball about its pole. -/
theorem integrableOn_fundamental_ball (hd : 3 ≤ d) (c : Vec d) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y => fundamental (y - c)) (euclideanBall c R) := by
  let _ : NeZero d := ⟨by omega⟩
  have h₀ : IntegrableOn (fun z : Vec d => fundamental z) (euclideanBall 0 R) := by
    simp only [fundamental_eq_radial]
    exact (integrableOn_radialPower_ball (by linarith : -(d : ℝ) < 2 - d) hR).const_mul _
  have hpre : (fun y : Vec d => y - c) ⁻¹' euclideanBall 0 R = euclideanBall c R := by
    ext y
    simp only [mem_preimage, mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_zero]
  rw [← hpre]
  exact ((measurePreserving_sub_right volume c).integrableOn_comp_preimage
    (measurableEmbedding_subRight c)).2 h₀

/-- A near–far bound for the mass of the fundamental solution on a set of finite
volume. The cutoff radius can be chosen independently of the location of the set. -/
theorem integral_fundamental_set_le (hd : 3 ≤ d) (c : Vec d) {E : Set (Vec d)}
    (hE : volume E ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y => fundamental (y - c)) E ∧
    (∫ y in E, fundamental (y - c)) ≤
      r ^ 2 / (2 * ((d : ℝ) - 2)) +
        (newtonConst d / ((d : ℝ) - 2)) * r ^ (2 - (d : ℝ)) * (volume E).toReal := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  let B := euclideanBall c r
  let f : Vec d → ℝ := fun y => fundamental (y - c)
  let M := (newtonConst d / ((d : ℝ) - 2)) * r ^ (2 - (d : ℝ))
  have hM : 0 ≤ M := mul_nonneg (div_nonneg newtonConst_nonneg (by linarith))
    (Real.rpow_nonneg hr.le _)
  have hf₀ (y : Vec d) : 0 ≤ f y := fundamental_nonneg hd _
  have hf : Measurable f := by
    unfold f
    simp_rw [fundamental_eq_radial]
    exact measurable_const.mul ((measurable_vecEuclideanNorm.comp
      (measurable_id.sub measurable_const)).pow_const _)
  have hB : MeasurableSet B := measurableSet_euclideanBall _ _
  have hBi : Integrable (B.indicator f) :=
    (integrable_indicator_iff hB).2 (integrableOn_fundamental_ball hd c hr)
  have hdom (y : Vec d) : f y ≤ B.indicator f y + M := by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact le_add_of_nonneg_right hM
    · rw [indicator_of_notMem hy, zero_add]
      have hdist : r ≤ vecEuclideanNorm (y - c) :=
        le_of_not_gt (fun h => hy ((mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mpr h))
      unfold f M
      rw [fundamental_eq_radial]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hdist (by linarith))
        (div_nonneg newtonConst_nonneg (by linarith))
  let _ : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.lt_top⟩
  have hc : Integrable (fun _ : Vec d => M) (volume.restrict E) := integrable_const M
  have hi : IntegrableOn f E := (hBi.integrableOn.add hc).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hf₀ y), Pi.add_apply] using hdom y)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y in E, B.indicator f y + M := integral_mono hi (hBi.integrableOn.add hc) hdom
    _ = (∫ y in E, B.indicator f y) + (volume E).toReal * M := by
      rw [integral_add hBi.integrableOn hc, setIntegral_const]
      simp only [Measure.real, smul_eq_mul]
    _ ≤ (∫ y in B, f y) + (volume E).toReal * M := by
      rw [← integral_indicator hB]
      exact add_le_add_left (integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun y => indicator_nonneg (fun _ _ => hf₀ _) y) hBi) _
    _ = _ := by
      rw [integral_fundamental_ball hd c hr]
      ring

/-- The Newtonian kernel mass is bounded by a dimensional constant times
`|E|^(2/d)`, as used for the removed-cell term in Section 16. -/
theorem integral_fundamental_set_le_volume_rpow (hd : 3 ≤ d) (c : Vec d) {E : Set (Vec d)}
    (hE : volume E ≠ ⊤) :
    (∫ y in E, fundamental (y - c)) ≤
      ((2 * ((d : ℝ) - 2))⁻¹ + newtonConst d / ((d : ℝ) - 2)) *
      (volume E).toReal ^ (2 / (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  by_cases hzero : volume E = 0
  · rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure, hzero, ENNReal.toReal_zero,
      Real.zero_rpow (by positivity : (2 : ℝ) / d ≠ 0), mul_zero]
  let t := (volume E).toReal
  have ht : 0 < t := ENNReal.toReal_pos hzero hE
  let r := t ^ (1 / (d : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have h₁ : r ^ (2 : ℕ) = t ^ (2 / (d : ℝ)) := by
    change (t ^ (1 / (d : ℝ))) ^ (2 : ℕ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring
  have h₂ : r ^ (2 - (d : ℝ)) * t = t ^ (2 / (d : ℝ)) := by
    change (t ^ (1 / (d : ℝ))) ^ (2 - (d : ℝ)) * t = _
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add_one ht.ne']
    congr 1
    field_simp
    ring
  refine (integral_fundamental_set_le hd c hE hr).2.trans_eq ?_
  change r ^ 2 / (2 * ((d : ℝ) - 2)) +
    (newtonConst d / ((d : ℝ) - 2)) * r ^ (2 - (d : ℝ)) * t = _
  rw [h₁, mul_assoc, h₂]
  ring

end

end IsotropicDrift.Foundations.NewtonGreen
