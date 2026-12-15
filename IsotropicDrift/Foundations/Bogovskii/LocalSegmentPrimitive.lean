/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.LocalSegmentIdentity
public import IsotropicDrift.Foundations.Bogovskii.RieszAverageBound

/-!
# Local primitives with a common Riesz majorant

For the Bogovskiĭ operators and Section 7 of an earlier version. The operators below act
on the common data space of integrable Euclidean fields on the
complete annulus. Values on a patch use the restricted data.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- A native vector field with integrable Euclidean magnitude. -/
@[expose] def IntegrableNativeFieldOn {d : ℕ} (U : Set (Vec d)) (Y : Vec d → Vec d) : Prop :=
  AEMeasurable Y (volumeOn U) ∧ IntegrableOn (fun x => vecEuclideanNorm (Y x)) U

/-- Differences belong to the same integrable data space. -/
theorem IntegrableNativeFieldOn.sub {d : ℕ} {U : Set (Vec d)} {Y Z : Vec d → Vec d}
    (hY : IntegrableNativeFieldOn U Y) (hZ : IntegrableNativeFieldOn U Z) :
    IntegrableNativeFieldOn U (Y - Z) := by
  refine ⟨hY.1.sub hZ.1, ?_⟩
  refine (hY.2.add hZ.2).mono'
    (continuous_vecEuclideanNorm.comp_aestronglyMeasurable (hY.1.sub hZ.1).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Pi.sub_apply]
  have h := vecEuclideanNorm_add_le (Y x) (-Z x)
  simpa only [← sub_eq_add_neg, vecEuclideanNorm_neg, Pi.add_apply] using h

/-- Scalar multiples belong to the same integrable data space. -/
theorem IntegrableNativeFieldOn.smul {d : ℕ} {U : Set (Vec d)} {Y : Vec d → Vec d}
    (hY : IntegrableNativeFieldOn U Y) (a : ℝ) :
    IntegrableNativeFieldOn U (a • Y) :=
  ⟨aemeasurable_const.smul hY.1, by
    change Integrable (fun x => vecEuclideanNorm ((a • Y) x)) (volumeOn U)
    simpa only [Pi.smul_apply, vecEuclideanNorm_smul] using hY.2.const_mul |a|⟩

/-- Restrict the common data to a smaller solve region. -/
theorem IntegrableNativeFieldOn.restrict {d : ℕ} {U V : Set (Vec d)} {Y : Vec d → Vec d}
    (hY : IntegrableNativeFieldOn U Y) (hVU : V ⊆ U) :
    IntegrableNativeFieldOn V Y :=
  ⟨hY.1.mono_ac (Measure.restrict_mono_set volume hVU).absolutelyContinuous,
    hY.2.mono_set hVU⟩

/-- A concrete local scalar primitive. The constant recovered on
gradients can depend on the chosen patch. The majorant uses the
same Riesz potential on the full solve region for every patch. -/
structure LocalSegmentPrimitive {d : ℕ} (Ω U : Set (Vec d)) where
  toFun : (Vec d → Vec d) → Vec d → ℝ
  bound : ℝ≥0∞
  bound_ne_top : bound ≠ ⊤
  measurable_apply : ∀ {Y}, IntegrableNativeFieldOn Ω Y → Measurable (toFun Y)
  enorm_le : ∀ {Y}, IntegrableNativeFieldOn Ω Y → ∀ x ∈ U,
    ‖toFun Y x‖ₑ ≤ bound * lintegralRieszOn Ω (fun z => ENNReal.ofReal (vecEuclideanNorm (Y z))) x
  congr_ae : ∀ {Y Z}, Y =ᵐ[volumeOn Ω] Z → toFun Y = toFun Z
  sub_ae : ∀ {Y Z}, IntegrableNativeFieldOn Ω Y → IntegrableNativeFieldOn Ω Z →
    toFun (Y - Z) =ᵐ[volumeOn U] toFun Y - toFun Z
  smul_ae : ∀ (a : ℝ) {Y}, IntegrableNativeFieldOn Ω Y → toFun (a • Y) =ᵐ[volumeOn U] a • toFun Y
  grad_ae : ∀ u : H1Function Ω, ∃ a : ℝ, toFun u.grad =ᵐ[volumeOn U] fun x => a - u x

/-- On a star-shaped patch the local primitive is the segment average. -/
noncomputable def localSegmentPrimitive_starShaped {d : ℕ} (hd : 0 < d)
    {Ω U A B V : Set (Vec d)} (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hΩV : Ω ⊆ V)
    (hA : MeasurableSet A) (hB : IsCompact B) (hAB : A ⊆ B) (hBU : B ⊆ U) (hA₀ : volume A ≠ 0)
    (hV : IsOpenBoundedConvexDomain V) {D : ℝ} (hVD : HasEuclideanDiameterLE V D) (hD : 0 < D)
    (hs : ∀ x ∈ U, ∀ y ∈ B, segment ℝ y x ⊆ U) :
    LocalSegmentPrimitive Ω U where
  toFun := segmentPotential U A
  bound := ENNReal.ofReal ((volume A).toReal⁻¹ * (D ^ d / d))
  bound_ne_top := ENNReal.ofReal_ne_top
  measurable_apply hY := measurable_segmentPotential_of_aemeasurable hU.measurableSet (hY.restrict hUΩ).1
  enorm_le hY x hx :=
    (enorm_segmentPotential_le_riesz_of_aemeasurable hd hU.measurableSet hA hD
      (fun _ hy => hVD (hΩV (hUΩ hx)) (hΩV (hUΩ (hBU (hAB hy))))) (hY.restrict hUΩ).1).trans
      (mul_le_mul_right (lintegralRieszOn_mono_set hUΩ _ x) _)
  congr_ae h :=
    segmentPotential_congr_ae hU.measurableSet (ae_mono (Measure.restrict_mono_set volume hUΩ) h)
  sub_ae hY hZ :=
    segmentPotential_sub_ae_of_aemeasurable hd hU.measurableSet hA hV
      (hUΩ.trans hΩV) (hAB.trans (hBU.trans (hUΩ.trans hΩV))) hVD hD
      (hY.restrict hUΩ).1 (hZ.restrict hUΩ).1 (hY.restrict hUΩ).2 (hZ.restrict hUΩ).2
  smul_ae a Y _ := (segmentPotential_smul U A a Y).eventuallyEq
  grad_ae u :=
    ⟨integralAverage A u, segmentPotential_h1_gradient hd hU hA hB hAB hBU hA₀ hV (hUΩ.trans hΩV)
      hVD hD hs (u.restrict hU hUΩ)⟩

/-- On a bounded solve region each primitive value is integrable
on its patch, as are its restrictions to any overlap. -/
theorem LocalSegmentPrimitive.integrableOn_apply {d : ℕ} (hd : 0 < d)
    {Ω U V : Set (Vec d)} (P : LocalSegmentPrimitive Ω U) (hΩ : MeasurableSet Ω) (hU : MeasurableSet U)
    (hUΩ : U ⊆ Ω) (hΩV : Ω ⊆ V) (hV : IsOpenBoundedConvexDomain V)
    {D : ℝ} (hD : 0 < D) (hVD : HasEuclideanDiameterLE V D)
    {Y : Vec d → Vec d} (hY : IntegrableNativeFieldOn Ω Y) : IntegrableOn (P.toFun Y) U := by
  let g := fun z => ENNReal.ofReal (vecEuclideanNorm (Y z))
  have hg : AEMeasurable g (volumeOn Ω) :=
    (measurable_vecEuclideanNorm.comp_aemeasurable hY.1).ennreal_ofReal
  have hR : (∫⁻ x in Ω, lintegralRieszOn Ω g x) < ⊤ := by
    have he := lintegral_lintegralRieszOn_le_of_subset hΩ hV hΩV hVD hD.le hg.measurable_mk
    simp_rw [← lintegralRieszOn_congr_ae hg.ae_eq_mk] at he
    rw [← lintegral_congr_ae hg.ae_eq_mk] at he
    exact he.trans_lt (ENNReal.mul_lt_top (lintegral_riesz_kernel_euclideanBall_lt_top hd (by positivity))
      hY.2.lintegral_lt_top)
  refine ⟨(P.measurable_apply hY).aestronglyMeasurable, ?_⟩
  change (∫⁻ x in U, ‖P.toFun Y x‖ₑ) < ⊤
  refine (setLIntegral_mono' hU (P.enorm_le hY)).trans_lt ?_
  rw [lintegral_const_mul _ (measurable_lintegralRieszOn Ω hg)]
  exact ENNReal.mul_lt_top P.bound_ne_top.lt_top ((lintegral_mono_set hUΩ).trans_lt hR)

end IsotropicDrift.Foundations.Bogovskii
