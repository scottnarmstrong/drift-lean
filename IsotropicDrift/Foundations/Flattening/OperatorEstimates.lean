/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.OperatorAssembly

/-!
# Uniform L² estimates for the flattening operators

Dividing the value operator by the radius weight gives a second
uniformly bounded operator. Its product with the radius weight recovers
the original value correction, including where the weight vanishes.
-/

public section

open Filter MeasureTheory Set PDE PDE.Trudinger
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.Flattening

variable {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} {C₁ : ℝ}
variable [Fintype ι]

namespace SamplingFamily

variable (A : SamplingFamily d ι Ω C₁)

private theorem radiusWeight_nonneg (x : Vec d) : 0 ≤ A.radiusWeight x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (A.radius_pos i).le (A.weight_nonneg i x)

private theorem enorm_div_le_of_le_mul {v r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) {M : ℝ≥0∞}
    (h : ‖v‖ₑ ≤ ENNReal.ofReal (K * r) * M) :
    ‖v / r‖ₑ ≤ ENNReal.ofReal K * M := by
  rcases hr.eq_or_lt with hzero | hpos
  · simp only [← hzero, div_zero, enorm_zero, zero_le]
  rw [Real.enorm_eq_ofReal_abs, abs_div, abs_of_nonneg hr, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hr)]
  rw [ENNReal.ofReal_mul hK] at h
  rw [← Real.enorm_eq_ofReal_abs]
  calc
    _ ≤ ENNReal.ofReal r⁻¹ * (ENNReal.ofReal K * ENNReal.ofReal r * M) :=
      mul_le_mul_right h _
    _ = (ENNReal.ofReal r * ENNReal.ofReal r⁻¹) * (ENNReal.ofReal K * M) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul hr, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

private theorem norm_bound_of_maximal {F : Type*} [NormedAddCommGroup F]
    {Z : Lp F 2 (volumeOn Ω)} {Y : HilbertVectorLp Ω 2} {K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    (h : ∀ᵐ x ∂volumeOn Ω, ‖Z x‖ₑ ≤ ENNReal.ofReal K * fieldMaximal Ω (fun y => (Y y).toVec) x)
    (hM : eLpNorm (l2FieldMajorant Ω fun y => (Y y).toVec) 2 volume ≤ ENNReal.ofReal H * ‖Y‖ₑ) :
    ‖Z‖ ≤ K * H * ‖Y‖ := by
  have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (Lp.aestronglyMeasurable Z)
    (g := l2FieldMajorant Ω fun y => (Y y).toVec)
    (h.mono fun x hx => by
      rw [enorm_eq_self]
      exact hx.trans (mul_le_mul_right (centeredBallMaximal_le_uncentered _ x) _))
  have he : ‖Z‖ₑ ≤ ENNReal.ofReal (K * H) * ‖Y‖ₑ := by
    rw [Lp.enorm_def, ENNReal.ofReal_mul hK, mul_assoc]
    exact hle.trans (mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hM) _)
  have hfinite := ENNReal.mul_ne_top (a := ENNReal.ofReal (K * H)) ENNReal.ofReal_ne_top
    (enorm_ne_top (x := Y))
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hK hH), toReal_enorm]
    using ENNReal.toReal_mono hfinite he

/-- The field operator and the normalized value operator have uniform
L² bounds, with a single constant chosen before the sampling data. -/
theorem exists_uniformL2Operators (d : ℕ) (hd : 2 ≤ d) (C₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] {Ω : Set (Vec d)}, MeasurableSet Ω →
        ∀ (A : SamplingFamily d ι Ω C₁)
        (G : HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2)
        (B : HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2),
        (∀ Y, ⇑(G Y) =ᵐ[volumeOn Ω] toHilbertVecField (A.gradientOperator fun x => (Y x).toVec)) →
        (∀ Y, ⇑(B Y) =ᵐ[volumeOn Ω] A.valueOperator fun x => (Y x).toVec) →
        ∃ N : HilbertVectorLp Ω 2 →L[ℝ] ScalarLp Ω 2,
          (∀ Y, ⇑(B Y) =ᵐ[volumeOn Ω] fun x => A.radiusWeight x * N Y x) ∧
          (∀ Y, ‖G Y‖ ≤ C * ‖Y‖) ∧ (∀ Y, ‖N Y‖ ≤ C * ‖Y‖) ∧
          ∀ Y, ⇑(N Y) =ᵐ[volumeOn Ω] fun x => B Y x / A.radiusWeight x := by
  obtain ⟨K, hK, hpt⟩ := exists_operator_maximal_bounds d hd C₁
  obtain ⟨H, hH, hmajor⟩ := exists_l2FieldMajorant_bound d
  refine ⟨K * H, mul_pos hK hH, ?_⟩
  intro ι _ Ω hΩ A G B hG hB
  let T (Y : HilbertVectorLp Ω 2) (x : Vec d) := B Y x / A.radiusWeight x
  have hmeas (Y : HilbertVectorLp Ω 2) : AEStronglyMeasurable (T Y) (volumeOn Ω) :=
    ((Lp.aestronglyMeasurable (B Y)).aemeasurable.div
      A.radiusWeight_continuous.measurable.aemeasurable).aestronglyMeasurable
  have hpoints (Y : HilbertVectorLp Ω 2) := hpt hΩ A (fun x => (Y x).toVec)
    (field_aemeasurable Y) (fieldMagnitude_memLp Y)
  have hT (Y : HilbertVectorLp Ω 2) : ∀ᵐ x ∂volumeOn Ω, ‖T Y x‖ₑ ≤
      ENNReal.ofReal K * fieldMaximal Ω (fun y => (Y y).toVec) x := by
    filter_upwards [hpoints Y, hB Y] with x hx hb
    exact enorm_div_le_of_le_mul (A.radiusWeight_nonneg x) hK.le (hb ▸ hx.2)
  have hbound (Y : HilbertVectorLp Ω 2) :
      eLpNorm (T Y) 2 (volumeOn Ω) ≤ ENNReal.ofReal (K * H) * ‖Y‖ₑ := by
    have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (hmeas Y)
      (g := l2FieldMajorant Ω fun y => (Y y).toVec)
      ((hT Y).mono fun x hx => by
        rw [enorm_eq_self]
        exact hx.trans (mul_le_mul_right (centeredBallMaximal_le_uncentered _ x) _))
    rw [ENNReal.ofReal_mul hK.le, mul_assoc]
    exact hle.trans (mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hmajor hΩ Y).2) _)
  have hmem (Y : HilbertVectorLp Ω 2) : MemLp (T Y) 2 (volumeOn Ω) :=
    (hbound Y).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)
  have hsub (Y Z : HilbertVectorLp Ω 2) : T (Y - Z) =ᵐ[volumeOn Ω] T Y - T Z := by
    simp only [T, map_sub]
    filter_upwards [Lp.coeFn_sub (B Y) (B Z)] with x hx
    simp only [hx, Pi.sub_apply, sub_div]
  have hsmul (a : ℝ) (Y : HilbertVectorLp Ω 2) : T (a • Y) =ᵐ[volumeOn Ω] a • T Y := by
    simp only [T, map_smul]
    filter_upwards [Lp.coeFn_smul a (B Y)] with x hx
    simp only [hx, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  let N := liftL2Operator T hmem hsub hsmul hbound
  have hN (Y : HilbertVectorLp Ω 2) : ⇑(N Y) =ᵐ[volumeOn Ω] T Y :=
    liftL2Operator_apply_ae T hmem hsub hsmul hbound Y
  refine ⟨N, ?_, ?_, ?_, hN⟩
  · intro Y
    filter_upwards [hN Y, hpoints Y, hB Y] with x hn hx hb
    rw [hn]
    change B Y x = A.radiusWeight x * (B Y x / A.radiusWeight x)
    by_cases hzero : A.radiusWeight x = 0
    · have he : ‖B Y x‖ₑ ≤ 0 := by
        rw [hb]
        simpa only [hzero, mul_zero, ENNReal.ofReal_zero, zero_mul] using hx.2
      simp only [hzero, zero_mul]
      exact enorm_eq_zero.mp (nonpos_iff_eq_zero.mp he)
    · rw [mul_div_cancel₀ _ hzero]
  · intro Y
    refine norm_bound_of_maximal hK.le hH.le ?_ (hmajor hΩ Y).2
    filter_upwards [hG Y, hpoints Y] with x hx h
    have he : ‖G Y x‖ₑ = ENNReal.ofReal
        (vecEuclideanNorm (A.gradientOperator (fun y => (Y y).toVec) x)) := by
      rw [hx, ← ofReal_norm, toHilbertVecField, HilbertVec.norm_eq_vecEuclideanNorm,
        HilbertVec.toVec_toHilbertVec]
    rw [he]
    exact h.1
  · intro Y
    apply norm_bound_of_maximal hK.le hH.le _ (hmajor hΩ Y).2
    filter_upwards [hN Y, hT Y] with x hx h
    rw [hx]
    exact h

end SamplingFamily

end IsotropicDrift.Foundations.Flattening
