/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.PatchB.Linear
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.WeakDerivative.Congruence

/-!
# Sobolev tools for Stage 3

* `stage3_isW10pIn_indicator`: a function of `W^{1,2}_0(D)` extended by zero lies in `W^{1,2}_0(U)`
  for open `D ⊆ U`, with the extended gradient.
* `stage3_grad_ae_zero_of_const`: a weak gradient vanishes almost everywhere on an open set where
  the function is almost everywhere constant.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- Euclidean balls are open. -/
theorem stage3_isOpen_eBall (z : Vec d) (r : ℝ) : IsOpen (eBall z r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

/-- Cubes with the same centre are nested by side. -/
theorem stage3_cube_mono {x : Vec d} {R R' : ℝ} (h : R ≤ R') : cube x R ⊆ cube x R' := by
  intro y hy i _
  have := hy i (mem_univ i)
  exact ⟨by linarith only [this.1, h], by linarith only [this.2, h]⟩

/-- The indicator of a measurable set respects almost-everywhere equality on the set. -/
theorem stage3_indicator_congr {D : Set (Vec d)} (hD : MeasurableSet D) {E : Type*} [Zero E]
    {f g : Vec d → E} (h : f =ᵐ[volume.restrict D] g) :
    D.indicator f =ᵐ[volume] D.indicator g := by
  filter_upwards [(ae_restrict_iff' hD).mp h] with x hx
  by_cases hxD : x ∈ D
  · rw [indicator_of_mem hxD, indicator_of_mem hxD, hx hxD]
  · rw [indicator_of_notMem hxD, indicator_of_notMem hxD]

/-- `IsW10pIn 2` only depends on the almost-everywhere class of the data. -/
theorem stage3_isW10pIn_congr {S : Set (Vec d)} {f f' : Vec d → ℝ}
    {Df Df' : Vec d → Vec d} (h : IsW10pIn 2 S f Df) (hf : f =ᵐ[volume.restrict S] f')
    (hD : Df =ᵐ[volume.restrict S] Df') : IsW10pIn 2 S f' Df' := by
  obtain ⟨u, hu, h1, h2⟩ := h
  exact ⟨u, hu, h1.trans hf, h2.trans hD⟩

/-- Zero extension of a `W^{1,2}_0(D)` function to the open set `U ⊇ D`. -/
theorem stage3_isW10pIn_indicator {U D : Set (Vec d)} (hU : IsOpen U) (hD : IsOpen D)
    (hDU : D ⊆ U) {g : Vec d → ℝ} {Dg : Vec d → Vec d} (h : IsW10pIn 2 D g Dg) :
    IsW10pIn 2 U (D.indicator g) (D.indicator Dg) := by
  obtain ⟨w, hw1, hw2⟩ := IsotropicDrift.Foundations.PatchB.exists_h10_of_isW10pIn h
  refine ⟨(w.zeroExtend hU hD hDU).toH1Function.toW1pFunction,
    (w.zeroExtend hU hD hDU).hasSupportedSmoothApproximation, ?_, ?_⟩
  · have h1 : (w.zeroExtend hU hD hDU).toH1Function.toFun = D.indicator w.toFun := rfl
    change (w.zeroExtend hU hD hDU).toH1Function.toFun =ᵐ[volume.restrict U] _
    rw [h1]
    exact ae_restrict_of_ae (stage3_indicator_congr hD.measurableSet hw1)
  · have h1 : (w.zeroExtend hU hD hDU).toH1Function.grad = D.indicator w.grad := rfl
    change (w.zeroExtend hU hD hDU).toH1Function.grad =ᵐ[volume.restrict U] _
    rw [h1]
    exact ae_restrict_of_ae (stage3_indicator_congr hD.measurableSet hw2)

/-- A weak gradient vanishes a.e. on an open set where the function is a.e. constant. -/
theorem stage3_grad_ae_zero_of_const {V : Set (Vec d)} (hV : IsOpen V)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : HasWeakGradientOn V u Du)
    (huLoc : LocallyIntegrableOn u V volume)
    (hDu : ∀ i, LocallyIntegrableOn (fun x => Du x i) V volume) {c : ℝ}
    (hc : ∀ᵐ x ∂volume.restrict V, u x = c) :
    ∀ᵐ x ∂volume.restrict V, Du x = 0 := by
  have hconst : ContDiff ℝ 1 (fun _ : Vec d => c) := contDiff_const
  have hcLoc : LocallyIntegrableOn (fun _ : Vec d => c) V volume :=
    (locallyIntegrable_const c).locallyIntegrableOn V
  have hzero : ∀ i, LocallyIntegrableOn (fun x => (fderiv ℝ (fun _ : Vec d => c) x) (basisVec i))
      V volume := by
    intro i
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply]
    exact (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn V
  have hall : ∀ i, ∀ᵐ x ∂volume.restrict V, Du x i = 0 := by
    intro i
    have h := HasWeakPartialDerivOn.ae_eq_of_ae_eq_value hV huLoc hcLoc (hDu i) (hzero i) hc
      (hu i) (HasWeakPartialDerivOn.of_contDiff hconst)
    filter_upwards [h] with x hx
    simpa using hx
  filter_upwards [ae_all_iff.mpr hall] with x hx
  funext i
  exact hx i

end IsotropicDrift.UpdateStage3
