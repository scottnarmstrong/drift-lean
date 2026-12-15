/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.CenteredSegmentPrimitive
import IsotropicDrift.Foundations.Bogovskii.AffineRieszScale
import PDEFoundation.PDE.DGNM.Scaling

/-!
# Uniform centered scalar primitives on annuli

Section 7 of an earlier version. A single operator on each
radius-ratio template determines all its translates and dilates.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem affineImage_inverse_eq {d : ℕ} {U S : Set (Vec d)} (c : Vec d)
    {R : ℝ} (hR : 0 < R) (hS : translateSet c (R • U) = S) :
    R⁻¹ • translateSet (-c) S = U := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hR.ne'), inv_inv,
    mem_translateSet_iff_sub_mem, sub_neg_eq_add, ← hS, mem_translateSet_iff_sub_mem,
    add_sub_cancel_right, Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', smul_smul,
    inv_mul_cancel₀ hR.ne', one_smul]

/-- The affine volume factor cancels in the normalized average. -/
theorem integralAverage_comp_affineScale_native {d : ℕ} (c : Vec d) {R : ℝ} (hR : 0 < R)
    (U : Set (Vec d)) (f : Vec d → ℝ) :
    integralAverage U (fun y => f (R • y + c)) = integralAverage (translateSet c (R • U)) f := by
  let S := translateSet c (R • U)
  have hm : volume U = ENNReal.ofReal ((R ^ d)⁻¹) * volume S := by
    have h := congrArg (fun μ : Measure (Vec d) => μ univ) (DGNM.map_affineScale_volumeOn c hR U)
    have hTm : Measurable (fun y : Vec d => R • y + c) := (DGNM.affineScale c hR.ne').measurable
    change Measure.map (fun y : Vec d => R • y + c) (volumeOn U) univ =
      (ENNReal.ofReal ((R ^ d)⁻¹) • volumeOn S) univ at h
    rwa [Measure.map_apply hTm MeasurableSet.univ, preimage_univ, Measure.smul_apply,
      volumeOn, volumeOn, Measure.restrict_apply_univ, Measure.restrict_apply_univ, smul_eq_mul] at h
  have hmr : (volume U).toReal = (R ^ d)⁻¹ * (volume S).toReal := by
    rw [hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hR.le d))]
  unfold integralAverage
  rw [DGNM.setIntegral_comp_affineScale c hR U f, hmr, mul_inv_rev]
  have hRpow : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
  rw [inv_inv]
  field_simp
  rfl

/-- Uniform pointwise Riesz bound and exact mean-gradient identity for
the centered scalar annular homotopy, with linearity on volume classes. -/
theorem exists_annular_segmentPrimitive {d : ℕ} (hd : 1 < d) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      let S := roundAnnulus c (R * a) R
      ∃ Q : LocalSegmentPrimitive S S, Q.bound = C ∧
        ∀ u : H1Function S, Q.toFun u.grad =ᵐ[volumeOn S] fun x => integralAverage S u - u x := by
  let U := roundAnnulus (0 : Vec d) a 1
  obtain ⟨P, hP⟩ := exists_centeredSegmentPrimitive_roundAnnulus hd (0 : Vec d) ha₀ ha₁
  refine ⟨P.bound, P.bound_ne_top, ?_⟩
  intro c R hR S
  let T := fun y : Vec d => R • y + c
  let K := fun x : Vec d => R⁻¹ • (x - c)
  have hKT (y : Vec d) : K (T y) = y := by
    simp only [K, T, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hTK (x : Vec d) : T (K x) = x := by
    simp only [T, K, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, sub_add_cancel]
  have hKm : Measurable K := by unfold K; fun_prop
  have hS : translateSet c (R • U) = S := affineImage_roundAnnulus c hR a
  have htrans {G : Vec d → Prop} := DGNM.ae_comp_affineScale_iff c hR (V := U) (P := G)
  rw [hS] at htrans
  have hTU (x : Vec d) (hx : x ∈ S) : K x ∈ U := by
    have h : T (K x) ∈ translateSet c (R • U) := by rwa [hTK, hS]
    simpa only [T, mem_translateSet_iff_sub_mem, add_sub_cancel_right,
      Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', smul_smul, inv_mul_cancel₀ hR.ne', one_smul] using h
  have hmap := DGNM.map_affineScale_volumeOn c hR U
  rw [hS] at hmap
  have hdata {Y} (hY : IntegrableNativeFieldOn S Y) : IntegrableNativeFieldOn U (Y ∘ T) := by
    have hmeas : AEMeasurable Y (Measure.map T (volumeOn U)) := by
      change AEMeasurable Y (Measure.map (fun y => R • y + c) (volumeOn U))
      rw [hmap]
      exact hY.1.smul_measure _
    have hinteg : IntegrableOn (fun x => vecEuclideanNorm (Y x)) (translateSet c (R • U)) :=
      hS.symm ▸ hY.2
    exact ⟨hmeas.comp_measurable (DGNM.affineScale c hR.ne').measurable,
      DGNM.integrableOn_comp_affineScale c hR hinteg⟩
  let Qf := fun (Y : Vec d → Vec d) x => R * P.toFun (Y ∘ T) (K x)
  have hgrad (u : H1Function S) :
      Qf u.grad =ᵐ[volumeOn S] fun x => integralAverage S u - u x := by
    let v := DGNM.H1copy ((u.translate (-c)).dilate (inv_pos.mpr hR))
      (affineImage_inverse_eq c hR hS) (fun y => R⁻¹ * u (T y))
      (fun y => by simp only [H1Function.dilate_toFun, H1Function.translate_toFun, inv_inv, sub_neg_eq_add, T])
      (u.grad ∘ T) (fun y => by
        simp only [H1Function.dilate_grad, H1Function.translate_grad, inv_inv, sub_neg_eq_add, Function.comp_apply, T])
    have hm : integralAverage U v = R⁻¹ * integralAverage S u := by
      change integralAverage U (R⁻¹ • (⇑u ∘ T)) = _
      rw [integralAverage_smul_native, show integralAverage U (⇑u ∘ T) =
        integralAverage (translateSet c (R • U)) u from integralAverage_comp_affineScale_native c hR U u, hS]
    apply htrans.mp
    filter_upwards [hP v] with y hy
    change P.toFun (u.grad ∘ T) y = integralAverage U v - R⁻¹ * u (T y) at hy
    change Qf u.grad (T y) = integralAverage S u - u (T y)
    rw [show Qf u.grad (T y) = R * P.toFun (u.grad ∘ T) y by simp only [Qf, hKT], hy, hm,
      mul_sub, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  refine ⟨{
    toFun := Qf
    bound := P.bound
    bound_ne_top := P.bound_ne_top
    measurable_apply := fun hY => measurable_const.mul ((P.measurable_apply (hdata hY)).comp hKm)
    congr_ae := fun {Y Z} h => by
      unfold Qf
      rw [P.congr_ae (show Y ∘ T =ᵐ[volumeOn U] Z ∘ T from
        htrans.mpr h)]
    enorm_le := ?_
    sub_ae := ?_
    smul_ae := ?_
    grad_ae := fun u => ⟨integralAverage S u, hgrad u⟩ }, rfl, hgrad⟩
  · intro Y hY x hx
    let g := fun z => ENNReal.ofReal (vecEuclideanNorm (Y z))
    have hg : AEMeasurable g (volumeOn (translateSet c (R • U))) := by
      rw [hS]
      exact (measurable_vecEuclideanNorm.comp_aemeasurable hY.1).ennreal_ofReal
    have hs := ofReal_mul_lintegralRieszOn_affine c hR U hg (K x)
    rw [hS, show R • K x + c = x from hTK x] at hs
    have hp := P.enorm_le (hdata hY) (K x) (hTU x hx)
    change ‖Qf Y x‖ₑ ≤ P.bound * lintegralRieszOn S g x
    rw [show Qf Y x = R * P.toFun (Y ∘ T) (K x) from rfl,
      enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_pos hR, ← hs, mul_left_comm P.bound]
    exact mul_le_mul_right hp _
  · intro Y Z hY hZ
    apply htrans.mp
    filter_upwards [P.sub_ae (hdata hY) (hdata hZ)] with y hy
    change R * P.toFun (Y ∘ T - Z ∘ T) (K (T y)) =
      R * P.toFun (Y ∘ T) (K (T y)) - R * P.toFun (Z ∘ T) (K (T y))
    rw [hKT]
    simpa only [Pi.sub_apply, mul_sub] using congrArg (R * ·) hy
  · intro b Y hY
    apply htrans.mp
    filter_upwards [P.smul_ae b (hdata hY)] with y hy
    change R * P.toFun (b • (Y ∘ T)) (K (T y)) = b * (R * P.toFun (Y ∘ T) (K (T y)))
    change P.toFun (b • (Y ∘ T)) y = b * P.toFun (Y ∘ T) y at hy
    rw [hKT, hy]
    ring

end IsotropicDrift.Foundations.Bogovskii
