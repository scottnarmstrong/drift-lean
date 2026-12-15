/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AnnularSegmentCover

/-!
# The centered scalar segment primitive

Section 7 of an earlier version. Centering is performed on
the whole annulus, after the patchwise additive constants agree.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- A Sobolev gradient is admissible annular data. -/
theorem integrableNativeFieldOn_h1Gradient {d : ℕ} {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    (u : H1Function U) : IntegrableNativeFieldOn U u.grad := by
  let : IsFiniteMeasure (volumeOn U) :=
    ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact hU.lt_top⟩
  refine ⟨AEMeasurable.of_eval fun i => (u.gradMemL2 i).aestronglyMeasurable.aemeasurable, ?_⟩
  have h := (gradMemLpOn_iff_memLp_toHilbertVecField.mp u.gradMemL2).norm.integrable (by norm_num)
  change Integrable (fun x => vecEuclideanNorm (u.grad x)) (volumeOn U)
  simpa only [HilbertVec.norm_eq_vecEuclideanNorm, toHilbertVecField, HilbertVec.toVec_toHilbertVec] using h

/-- Subtracting the complete average preserves the Riesz bound
and sends Sobolev gradients to their mean minus their value. -/
theorem exists_centeredSegmentPrimitive {d : ℕ} (hd : 0 < d) {U V : Set (Vec d)}
    (hU : MeasurableSet U) (hU₀ : volume U ≠ 0) (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V)
    {D : ℝ} (hD : 0 < D) (hVD : HasEuclideanDiameterLE V D) (P : LocalSegmentPrimitive U U) :
    ∃ Q : LocalSegmentPrimitive U U,
      ∀ u : H1Function U, Q.toFun u.grad =ᵐ[volumeOn U] fun x => integralAverage U u - u x := by
  let m := fun Y => integralAverage U (P.toFun Y)
  let K := ∫⁻ z in euclideanBall (0 : Vec d) (D + 1),
    ENNReal.ofReal (vecEuclideanNorm z ^ ((1 : ℝ) - d))
  let B := ENNReal.ofReal (D ^ ((1 : ℝ) - d))
  let C := ENNReal.ofReal (volume U).toReal⁻¹ * P.bound * K * B⁻¹
  have hC : C ≠ ⊤ := by
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top P.bound_ne_top.lt_top)
      (lintegral_riesz_kernel_euclideanBall_lt_top hd (by positivity)))
      (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hD _)))).ne
  have hi {Y} (hY : IntegrableNativeFieldOn U Y) :=
    P.integrableOn_apply hd hU hU Subset.rfl hUV hV hD hVD hY
  have hmsub {Y Z} (hY : IntegrableNativeFieldOn U Y) (hZ : IntegrableNativeFieldOn U Z) :
      m (Y - Z) = m Y - m Z :=
    (integralAverage_congr_ae_native (P.sub_ae hY hZ)).trans (integralAverage_sub_native (hi hY) (hi hZ))
  have hmsmul (a : ℝ) {Y} (hY : IntegrableNativeFieldOn U Y) : m (a • Y) = a * m Y :=
    (integralAverage_congr_ae_native (P.smul_ae a hY)).trans (integralAverage_smul_native U a _)
  have hUtop := ne_top_of_le_ne_top hV.isSobolevRegularDomain.volume_lt_top.ne (measure_mono hUV)
  have hgrad (u : H1Function U) :
      (fun x => P.toFun u.grad x - m u.grad) =ᵐ[volumeOn U] fun x => integralAverage U u - u x := by
    obtain ⟨a, ha⟩ := P.grad_ae u
    let : IsFiniteMeasure (volumeOn U) :=
      ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact hUtop.lt_top⟩
    have hmu : m u.grad = a - integralAverage U u := by
      rw [show m u.grad = integralAverage U (P.toFun u.grad) from rfl,
        integralAverage_congr_ae_native ha]
      change integralAverage U ((fun _ => a) - ⇑u) = _
      rw [integralAverage_sub_native (integrable_const a) (u.memL2.integrable (by norm_num)),
        integralAverage_const_native hU₀ hUtop]
    filter_upwards [ha] with x hx
    rw [hx, hmu]
    ring
  refine ⟨{
    toFun := fun Y x => P.toFun Y x - m Y
    bound := P.bound + C
    bound_ne_top := (ENNReal.add_lt_top.mpr ⟨P.bound_ne_top.lt_top, hC.lt_top⟩).ne
    measurable_apply := fun hY => (P.measurable_apply hY).sub measurable_const
    congr_ae := fun h => by simp only [m, P.congr_ae h]
    enorm_le := ?_
    sub_ae := ?_
    smul_ae := ?_
    grad_ae := fun u => ⟨integralAverage U u, hgrad u⟩ }, hgrad⟩
  · intro Y hY x hx
    have hm := enorm_integralAverage_le_riesz_factor hd hU hV hUV hU Subset.rfl hD hVD
      (measurable_vecEuclideanNorm.comp_aemeasurable hY.1).ennreal_ofReal (P.enorm_le hY) (hUV hx)
    rw [add_mul]
    exact enorm_sub_le.trans (add_le_add (P.enorm_le hY x hx) hm)
  · intro Y Z hY hZ
    filter_upwards [P.sub_ae hY hZ] with x hx
    simp only [Pi.sub_apply] at *
    rw [hx, hmsub hY hZ]
    ring
  · intro a Y hY
    filter_upwards [P.smul_ae a hY] with x hx
    simp only [Pi.smul_apply, smul_eq_mul] at *
    rw [hx, hmsmul a hY, mul_sub]

/-- A centered primitive on a fixed round annulus. -/
theorem exists_centeredSegmentPrimitive_roundAnnulus {d : ℕ} (hd : 1 < d) (c : Vec d)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    ∃ Q : LocalSegmentPrimitive (roundAnnulus c r R) (roundAnnulus c r R),
      ∀ u : H1Function (roundAnnulus c r R),
        Q.toFun u.grad =ᵐ[volumeOn (roundAnnulus c r R)] fun x => integralAverage (roundAnnulus c r R) u - u x := by
  have hR := hr.trans_lt hrR
  have ho := isOpen_roundAnnulus c r R
  have hn := (isPathConnected_roundAnnulus hd c hr hrR).nonempty
  obtain ⟨P⟩ := nonempty_localSegmentPrimitive_roundAnnulus hd c hr hrR
  apply exists_centeredSegmentPrimitive (by omega) ho.measurableSet (ho.measure_pos volume hn).ne'
    (isOpenBoundedConvexDomain_euclideanBall c hR)
    (fun _ hx => (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr hx.2)
    (by positivity) (hasEuclideanDiameterLE_euclideanBall c hR) P

end IsotropicDrift.Foundations.Bogovskii
