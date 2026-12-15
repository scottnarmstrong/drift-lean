/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.LpPatchJoin
public import IsotropicDrift.Foundations.Bogovskii.ZeroBoundaryScale

/-!
# Scale invariance of the finite-exponent divergence inverse

The value transformation carries a factor of the radius;
the derivative transformation leaves the amplitude unchanged.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- An affine image of a solve set has the same first-derivative
divergence bound as the original set. -/
theorem hasLpDivergenceEstimate_affine {d : ℕ} {U : Set (Vec d)} {p r : ℝ≥0∞}
    (hsolve : hasLpDivergenceEstimate U p r) :
    ∃ C B : ℝ≥0∞, C ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      ∀ {f : Vec d → ℝ}, MemLp f p (volumeOn (translateSet c (R • U))) →
        (∫ x in translateSet c (R • U), f x) = 0 →
        ∃ w : Fin d → W1pFunction (translateSet c (R • U)) p,
          (∀ i, (w i).HasSupportedSmoothApproximation) ∧
          (∀ᵐ x ∂volumeOn (translateSet c (R • U)), ∑ i, (w i).grad x i = f x) ∧
          (∀ i j, eLpNorm (fun x => (w i).grad x j) p (volumeOn (translateSet c (R • U))) ≤
            C * eLpNorm f p (volumeOn (translateSet c (R • U)))) ∧
          ∀ i, eLpNorm (w i) r (volumeOn (translateSet c (R • U))) ≤
            (ENNReal.ofReal R * B) * eLpNorm f r (volumeOn (translateSet c (R • U))) := by
  obtain ⟨C, B, hC, hB, hsolve⟩ := hsolve
  refine ⟨C, B, hC, hB, ?_⟩
  intro c R hR f hf hmean
  let V := translateSet c (R • U)
  let f₀ (y : Vec d) := f (R • y + c)
  have hmap : MemLp f p (Measure.map (fun y => R • y + c) (volumeOn U)) := by
    rw [DGNM.map_affineScale_volumeOn c hR U]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hf₀ : MemLp f₀ p (volumeOn U) :=
    hmap.comp_of_map (DGNM.affineScale c hR.ne').measurable.aemeasurable
  have hm₀ : (∫ y in U, f₀ y) = 0 := by
    dsimp only [f₀]
    rw [DGNM.setIntegral_comp_affineScale c hR, hmean, mul_zero]
  obtain ⟨u, huA, hu, hnorm, hvalue⟩ := hsolve hf₀ hm₀
  let v (i : Fin d) := ((u i).dilate hR).translate c
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hu'⟩ := huA i
    exact ⟨affineSupportedSmoothApproximation hu' c hR⟩
  · apply (DGNM.ae_comp_affineScale_iff c hR (V := U)).mp
    filter_upwards [hu] with y hy
    simp only [v, W1pFunction.translate_grad, W1pFunction.dilate_grad, add_sub_cancel_right,
      smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    exact hy
  · intro i j
    let A := ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / p).toReal
    have hA₀ : A ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR d)))
      ENNReal.ofReal_ne_top).ne'
    have hAt : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
    have he : (fun y => (v i).grad (R • y + c) j) = fun y => (u i).grad y j := by
      funext y
      simp only [v, W1pFunction.translate_grad, W1pFunction.dilate_grad, add_sub_cancel_right,
        smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    have he₁ := DGNM.eLpNorm_comp_affineScale c hR U (fun x => (v i).grad x j) p
    rw [he] at he₁
    have he₂ : eLpNorm f₀ p (volumeOn U) = A * eLpNorm f p (volumeOn V) :=
      DGNM.eLpNorm_comp_affineScale c hR U f p
    have h := hnorm i j
    rw [he₁, he₂] at h
    have h' := mul_le_mul_right h A⁻¹
    change A⁻¹ * (A * eLpNorm (fun x => (v i).grad x j) p (volumeOn V)) ≤
      A⁻¹ * (C * (A * eLpNorm f p (volumeOn V))) at h'
    rw [mul_left_comm C A] at h'
    simpa only [ENNReal.inv_mul_cancel_left hA₀ hAt] using h'

  · intro i
    let A := ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / r).toReal
    have hA₀ : A ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR d)))
      ENNReal.ofReal_ne_top).ne'
    have hAt : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
    have he : (fun y => v i (R • y + c)) = R • (⇑(u i) : Vec d → ℝ) := by
      funext y
      simp only [v, W1pFunction.translate_toFun, W1pFunction.dilate_toFun, add_sub_cancel_right,
        smul_smul, inv_mul_cancel₀ hR.ne', one_smul, Pi.smul_apply, smul_eq_mul]
    have he₁ := DGNM.eLpNorm_comp_affineScale c hR U (⇑(v i) : Vec d → ℝ) r
    rw [he, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hR] at he₁
    have he₂ : eLpNorm f₀ r (volumeOn U) = A * eLpNorm f r (volumeOn V) :=
      DGNM.eLpNorm_comp_affineScale c hR U f r
    have h : eLpNorm (u i) r (volumeOn U) ≤ B * eLpNorm f₀ r (volumeOn U) := hvalue i
    rw [he₂] at h
    have h' := mul_le_mul_right h (ENNReal.ofReal R)
    change ENNReal.ofReal R * eLpNorm (u i) r (volumeOn U) ≤
      ENNReal.ofReal R * (B * (A * eLpNorm f r (volumeOn V))) at h'
    rw [he₁] at h'
    have h'' := mul_le_mul_right h' A⁻¹
    change A⁻¹ * (A * eLpNorm (v i) r (volumeOn V)) ≤
      A⁻¹ * (ENNReal.ofReal R * (B * (A * eLpNorm f r (volumeOn V)))) at h''
    rw [mul_left_comm B A, mul_left_comm (ENNReal.ofReal R) A] at h''
    simpa only [ENNReal.inv_mul_cancel_left hA₀ hAt, mul_assoc] using h''

end IsotropicDrift.Foundations.Bogovskii
