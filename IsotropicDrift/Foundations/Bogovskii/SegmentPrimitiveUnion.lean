/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.LocalSegmentPrimitive

/-!
# Gluing scalar primitives on overlapping patches

The average on the overlap adjusts the additive constant.
It also preserves the common Riesz bound.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Averages agree on almost-everywhere equal representatives. -/
theorem integralAverage_congr_ae_native {d : ℕ} {E : Set (Vec d)} {f g : Vec d → ℝ}
    (h : f =ᵐ[volumeOn E] g) : integralAverage E f = integralAverage E g := by
  unfold integralAverage
  rw [integral_congr_ae h]

/-- Averaging commutes with subtraction of integrable functions. -/
theorem integralAverage_sub_native {d : ℕ} {E : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : IntegrableOn f E) (hg : IntegrableOn g E) :
    integralAverage E (f - g) = integralAverage E f - integralAverage E g := by
  unfold integralAverage
  simp only [Pi.sub_apply]
  rw [integral_sub hf hg, mul_sub]

/-- Averaging commutes with multiplication by a scalar. -/
theorem integralAverage_smul_native {d : ℕ} (E : Set (Vec d)) (a : ℝ) (f : Vec d → ℝ) :
    integralAverage E (a • f) = a * integralAverage E f := by
  unfold integralAverage
  change (volume E).toReal⁻¹ * (∫ x in E, a * f x) = _
  rw [integral_const_mul]
  ring

/-- The average of a constant on a set of positive finite volume is that constant. -/
theorem integralAverage_const_native {d : ℕ} {E : Set (Vec d)}
    (hE₀ : volume E ≠ 0) (hEtop : volume E ≠ ⊤) (a : ℝ) :
    integralAverage E (fun _ => a) = a := by
  unfold integralAverage
  rw [setIntegral_const]
  change (volume E).toReal⁻¹ * ((volume E).toReal * a) = a
  rw [← mul_assoc, inv_mul_cancel₀ (ENNReal.toReal_pos hE₀ hEtop).ne', one_mul]

private theorem ae_patch {d : ℕ} {A B : Set (Vec d)} (hA : MeasurableSet A)
    {p q : Vec d → Prop} (hp : ∀ᵐ x ∂volumeOn A, p x) (hq : ∀ᵐ x ∂volumeOn B, q x) :
    ∀ᵐ x ∂volumeOn (A ∪ B), (x ∈ A → p x) ∧ (x ∉ A → q x) := by
  rw [volumeOn, ae_restrict_union_iff]
  have hp' := ae_restrict_of_ae (s := B) ((ae_restrict_iff' hA).mp hp)
  exact ⟨(hp.and (ae_restrict_mem hA)).mono (fun _ ⟨hx, hxA⟩ =>
    ⟨fun _ => hx, fun h => (h hxA).elim⟩),
    (hp'.and hq).mono (fun _ ⟨hx, hy⟩ => ⟨hx, fun _ => hy⟩)⟩

/-- Glue two local primitives by normalizing their difference on the overlap. -/
noncomputable def LocalSegmentPrimitive.union {d : ℕ} (hd : 0 < d)
    {Ω A B V : Set (Vec d)} (hΩ : MeasurableSet Ω) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAΩ : A ⊆ Ω) (hBΩ : B ⊆ Ω)
    (hΩV : Ω ⊆ V) (hV : IsOpenBoundedConvexDomain V) {D : ℝ} (hD : 0 < D)
    (hVD : HasEuclideanDiameterLE V D) (hE₀ : volume (A ∩ B) ≠ 0)
    (hEt : volume (A ∩ B) ≠ ⊤) (P : LocalSegmentPrimitive Ω A) (Q : LocalSegmentPrimitive Ω B) :
    LocalSegmentPrimitive Ω (A ∪ B) := by
  classical
  let E := A ∩ B
  have hE : MeasurableSet E := hA.inter hB
  have hEA : E ⊆ A := inter_subset_left
  have hEB : E ⊆ B := inter_subset_right
  let correction := fun Y => integralAverage E (Q.toFun Y - P.toFun Y)
  let K := ∫⁻ z in euclideanBall (0 : Vec d) (D + 1),
    ENNReal.ofReal (vecEuclideanNorm z ^ ((1 : ℝ) - d))
  let B₀ := ENNReal.ofReal (D ^ ((1 : ℝ) - d))
  let C := ENNReal.ofReal (volume E).toReal⁻¹ * (P.bound + Q.bound) * K * B₀⁻¹
  have hC : C ≠ ⊤ := by
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨P.bound_ne_top.lt_top, Q.bound_ne_top.lt_top⟩))
      (lintegral_riesz_kernel_euclideanBall_lt_top hd (by positivity)))
      (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hD _)))).ne
  have hcorr {Y} (hY : IntegrableNativeFieldOn Ω Y) (x : Vec d) (hx : x ∈ Ω) :
      ‖correction Y‖ₑ ≤ C * lintegralRieszOn Ω (fun z => ENNReal.ofReal (vecEuclideanNorm (Y z))) x := by
    apply enorm_integralAverage_le_riesz_factor hd hΩ hV hΩV hE (hEA.trans hAΩ) hD hVD
      (measurable_vecEuclideanNorm.comp_aemeasurable hY.1).ennreal_ofReal _ (hΩV hx)
    intro z hz
    rw [add_mul, add_comm (P.bound * _)]
    exact enorm_sub_le.trans (add_le_add (Q.enorm_le hY z hz.2) (P.enorm_le hY z hz.1))
  have hi {Y} (hY : IntegrableNativeFieldOn Ω Y) :
      IntegrableOn (Q.toFun Y - P.toFun Y) E :=
    ((Q.integrableOn_apply hd hΩ hB hBΩ hΩV hV hD hVD hY).mono_set hEB).sub
      ((P.integrableOn_apply hd hΩ hA hAΩ hΩV hV hD hVD hY).mono_set hEA)
  have hcsub {Y Z} (hY : IntegrableNativeFieldOn Ω Y) (hZ : IntegrableNativeFieldOn Ω Z) :
      correction (Y - Z) = correction Y - correction Z := by
    rw [← integralAverage_sub_native (hi hY) (hi hZ)]
    apply integralAverage_congr_ae_native
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hEA) (P.sub_ae hY hZ),
      ae_mono (Measure.restrict_mono_set volume hEB) (Q.sub_ae hY hZ)] with x hp hq
    simp only [Pi.sub_apply] at *
    rw [hp, hq]
    ring
  have hcsmul (a : ℝ) {Y} (hY : IntegrableNativeFieldOn Ω Y) :
      correction (a • Y) = a * correction Y := by
    rw [← integralAverage_smul_native]
    apply integralAverage_congr_ae_native
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hEA) (P.smul_ae a hY),
      ae_mono (Measure.restrict_mono_set volume hEB) (Q.smul_ae a hY)] with x hp hq
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
    rw [hp, hq, mul_sub]
  refine
    { toFun := fun Y x => if x ∈ A then P.toFun Y x else Q.toFun Y x - correction Y
      bound := P.bound + Q.bound + C
      bound_ne_top := ENNReal.add_lt_top.mpr
        ⟨(ENNReal.add_lt_top.mpr ⟨P.bound_ne_top.lt_top, Q.bound_ne_top.lt_top⟩), hC.lt_top⟩ |>.ne
      measurable_apply := fun hY => (P.measurable_apply hY).ite hA
        ((Q.measurable_apply hY).sub measurable_const)
      congr_ae := fun h => by
        simp only [correction, P.congr_ae h, Q.congr_ae h]
      enorm_le := ?_, sub_ae := ?_, smul_ae := ?_, grad_ae := ?_ }
  · intro Y hY x hx
    split_ifs with ha
    · exact (P.enorm_le hY x ha).trans (mul_le_mul_left
        ((le_self_add : P.bound ≤ P.bound + Q.bound).trans le_self_add) _)
    · have hb := hx.resolve_left ha
      refine enorm_sub_le.trans ((add_le_add (Q.enorm_le hY x hb) (hcorr hY x (hBΩ hb))).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_left (add_le_add_left (le_add_self : Q.bound ≤ P.bound + Q.bound) _) _
  · intro Y Z hY hZ
    filter_upwards [ae_patch hA (P.sub_ae hY hZ) (Q.sub_ae hY hZ)] with x hx
    simp only [Pi.sub_apply] at *
    by_cases ha : x ∈ A
    · simp [ha, hx.1 ha]
    · simp only [ite_eq_right ha, hx.2 ha, hcsub hY hZ]
      ring
  · intro a Y hY
    filter_upwards [ae_patch hA (P.smul_ae a hY) (Q.smul_ae a hY)] with x hx
    simp only [Pi.smul_apply, smul_eq_mul] at *
    by_cases ha : x ∈ A
    · simp [ha, hx.1 ha]
    · simp only [ite_eq_right ha, hx.2 ha, hcsmul a hY]
      ring
  · intro u
    obtain ⟨a, hp⟩ := P.grad_ae u
    obtain ⟨b, hq⟩ := Q.grad_ae u
    have hc : correction u.grad = b - a := by
      rw [← integralAverage_const_native hE₀ hEt (b - a)]
      apply integralAverage_congr_ae_native
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hEA) hp,
        ae_mono (Measure.restrict_mono_set volume hEB) hq] with x hpx hqx
      change Q.toFun u.grad x - P.toFun u.grad x = b - a
      rw [hpx, hqx]
      ring
    refine ⟨a, ?_⟩
    filter_upwards [ae_patch hA hp hq] with x hx
    by_cases ha : x ∈ A
    · simp [ha, hx.1 ha]
    · simp only [ite_eq_right ha, hx.2 ha, hc]
      ring

end IsotropicDrift.Foundations.Bogovskii
