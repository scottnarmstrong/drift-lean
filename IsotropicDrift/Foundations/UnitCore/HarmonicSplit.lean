/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.WeakDivergenceForm
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.PDE.DGNM.Bridge
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace

/-!
# The homogeneous and forced parts

The split (u-1=v_h+v_f) in Section 13. The forced
correction is extended by zero off the core exterior. Subtracting the
two flux equations makes the other part harmonic on that exterior.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter

namespace IsotropicDrift.Foundations.UnitCore

variable {d : ℕ} {U V : Set (Vec d)} {a : CoeffField d} {F : Vec d → Vec d}

private theorem pairing_indicator_right (V : Set (Vec d)) (p q : Vec d → Vec d) :
    (fun x => vecDot (p x) (V.indicator q x)) =
      V.indicator (fun x => vecDot (p x) (q x)) := by
  classical
  funext x
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, DGNM.vecDot_zero_right]

/-- Restriction of the flux equation preserves the all-H¹₀ formulation,
by extending a test by zero. -/
theorem restrict_zero_source_flux (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {u : H1Function U} (hu : IsWeakDivergenceFormH10SolutionOn a U u 0 F) :
    IsWeakDivergenceFormH10SolutionOn a V (u.restrict hV hVU) 0 F := by
  intro φ
  let w := φ.zeroExtend hU hV hVU
  have hw : w.grad = V.indicator φ.grad := H10Function.zeroExtend_grad hU hV hVU φ
  obtain ⟨hi, he⟩ := hu w
  have hI (p : Vec d → Vec d)
      (hp : IntegrableOn (fun x => vecDot (p x) (w.grad x)) U) :
      IntegrableOn (fun x => vecDot (p x) (φ.grad x)) V := by
    rw [hw, pairing_indicator_right] at hp
    have ht := (integrable_indicator_iff hV.measurableSet).mp hp
    rwa [IntegrableOn, Measure.restrict_restrict hV.measurableSet,
      inter_eq_self_of_subset_left hVU] at ht
  have hQ (p : Vec d → Vec d) :
      (∫ x in U, vecDot (p x) (w.grad x)) = ∫ x in V, vecDot (p x) (φ.grad x) := by
    rw [hw, pairing_indicator_right, integral_indicator hV.measurableSet,
      Measure.restrict_restrict hV.measurableSet, inter_eq_self_of_subset_left hVU]
  refine ⟨⟨hI _ hi.flux_integrable, ?_, hI _ hi.forcing_integrable⟩, ?_⟩
  · simp only [Pi.zero_apply, zero_mul, integrableOn_zero]
  · rw [hQ, hQ] at he
    simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_sub, H1Function.restrict_grad] using he

private theorem grad_congr_zero_source_flux {u v : H1Function U}
    (hgrad : v.grad =ᵐ[volumeOn U] u.grad)
    (hu : IsWeakDivergenceFormH10SolutionOn a U u 0 F) :
    IsWeakDivergenceFormH10SolutionOn a U v 0 F := by
  intro φ
  obtain ⟨hi, he⟩ := hu φ
  have eq : (fun x => vecDot (matVecMul (a x) (v.grad x)) (φ.grad x)) =ᵐ[volumeOn U]
      (fun x => vecDot (matVecMul (a x) (u.grad x)) (φ.grad x)) := by
    filter_upwards [hgrad] with x hx
    rw [hx]
  exact ⟨⟨hi.flux_integrable.congr eq.symm, hi.source_integrable, hi.forcing_integrable⟩,
    (integral_congr_ae eq).trans he⟩

private theorem is_harmonic_of_flux_zero {u : H1Function U}
    (hzero : ∀ᵐ x ∂volumeOn U, F x = 0)
    (hu : IsWeakDivergenceFormH10SolutionOn a U u 0 F) :
    IsWeakDivergenceFormH10SolutionOn a U u 0 0 := by
  intro φ
  obtain ⟨hi, he⟩ := hu φ
  have h : (∫ x in U, vecDot (F x) (φ.grad x)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with x hx
    simp only [hx, DGNM.vecDot_zero_left, Pi.zero_apply]
  refine ⟨⟨hi.flux_integrable, hi.source_integrable, ?_⟩, ?_⟩
  · simp only [Pi.zero_apply, DGNM.vecDot_zero_left, integrableOn_zero]
  · simpa only [h, Pi.zero_apply, zero_mul, DGNM.vecDot_zero_left, integral_zero, sub_zero] using he

private theorem sub_same_flux_harmonic {u v : H1Function U}
    (hu : IsWeakDivergenceFormH10SolutionOn a U u 0 F)
    (hv : IsWeakDivergenceFormH10SolutionOn a U v 0 F) :
    IsWeakDivergenceFormH10SolutionOn a U (u - v) 0 0 := by
  intro φ
  obtain ⟨hi, he⟩ := hu φ
  obtain ⟨hj, hf⟩ := hv φ
  have heq (x : Vec d) : vecDot (matVecMul (a x) ((u - v).grad x)) (φ.grad x) =
      vecDot (matVecMul (a x) (u.grad x)) (φ.grad x) -
        vecDot (matVecMul (a x) (v.grad x)) (φ.grad x) := by
    change vecDot ((a x).mulVec (u.grad x - v.grad x)) (φ.grad x) = _
    rw [Matrix.mulVec_sub]
    simp only [vecDot, matVecMul_apply, Matrix.mulVec, dotProduct, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib]
  refine ⟨⟨(hi.flux_integrable.sub hj.flux_integrable).congr
    (Eventually.of_forall fun x => (heq x).symm), hi.source_integrable, ?_⟩, ?_⟩
  · simp only [Pi.zero_apply, DGNM.vecDot_zero_left, integrableOn_zero]
  · simp only [heq, Pi.zero_apply, zero_mul, DGNM.vecDot_zero_left, integral_zero, sub_zero]
    rw [integral_sub hi.flux_integrable hj.flux_integrable, he, hf, sub_self]

/-- The split into two globally zero-trace representatives, with
the harmonic equations on the two punctured domains of the paper. -/
theorem exists_harmonic_forced_split {W H G : Set (Vec d)} (hW : IsOpen W)
    [IsFiniteMeasure (volumeOn W)] (hH : IsClosed H) (hG : IsClosed G) (hHG : H ⊆ G)
    {u : H1Function W} (htrace : MemH10 W (fun x => u x - 1))
    (hu : IsWeakDivergenceFormH10SolutionOn a (W \ H)
      (u.restrict (hW.sdiff hH) sdiff_subset) 0 F)
    (hF : ∀ᵐ x ∂volumeOn (W \ G), F x = 0)
    (v : H10Function (W \ H))
    (hv : IsWeakDivergenceFormH10SolutionOn a (W \ H) v.toH1Function 0 F) :
    ∃ v_h v_f : H10Function W,
      (∀ x, u x - 1 = v_h x + v_f x) ∧
      v_f.toFun = (W \ H).indicator v.toFun ∧
      IsWeakDivergenceFormH10SolutionOn a (W \ H)
        (v_h.toH1Function.restrict (hW.sdiff hH) sdiff_subset) 0 0 ∧
      IsWeakDivergenceFormH10SolutionOn a (W \ G)
        (v_f.toH1Function.restrict (hW.sdiff hG) sdiff_subset) 0 0 := by
  let Ω := W \ H
  let V := W \ G
  have hΩ : IsOpen Ω := hW.sdiff hH
  have hV : IsOpen V := hW.sdiff hG
  have hΩW : Ω ⊆ W := sdiff_subset
  have hVW : V ⊆ W := sdiff_subset
  have hVΩ : V ⊆ Ω := fun _ hx => ⟨hx.1, fun hi => hx.2 (hHG hi)⟩
  obtain ⟨z, hz⟩ := htrace
  let v_f := v.zeroExtend hW hΩ hΩW
  let v_h := h10Sub z v_f
  have hgf : v_f.grad = Ω.indicator v.grad := H10Function.zeroExtend_grad hW hΩ hΩW v
  have heq₁ : z.grad =ᵐ[volumeOn W] u.grad := by
    have he : z.toFun =ᵐ[volumeOn W] (u - H1Function.const 1).toFun :=
      Eventually.of_forall (congrFun hz)
    have hg := RoughDrift.grad_ae_eq_of_ae_eq hW z.toH1Function _ he
    filter_upwards [hg] with x hx
    change z.grad x = u.grad x - 0 at hx
    rwa [sub_zero] at hx
  refine ⟨v_h, v_f, ?_, H10Function.zeroExtend_toFun hW hΩ hΩW v, ?_, ?_⟩
  · intro x
    rw [← congrFun hz x]
    change z x = z x - v_f x + v_f x
    exact (sub_add_cancel _ _).symm
  · have hdiff := sub_same_flux_harmonic hu hv
    apply grad_congr_zero_source_flux _ hdiff
    have hrestrict : volumeOn Ω ≤ volumeOn W := Measure.restrict_mono_set volume hΩW
    filter_upwards [ae_mono hrestrict heq₁, ae_restrict_mem hΩ.measurableSet] with x hx hmem
    change z.grad x - v_f.grad x = u.grad x - v.grad x
    rw [hx, hgf, indicator_of_mem hmem]
  · apply grad_congr_zero_source_flux _
      (is_harmonic_of_flux_zero hF (restrict_zero_source_flux hΩ hV hVΩ hv))
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    change v_f.grad x = v.grad x
    rw [hgf, indicator_of_mem (hVΩ hx)]

end IsotropicDrift.Foundations.UnitCore
