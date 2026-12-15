/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.ZeroBoundary
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Zero trace on unions of components

Restricting an `H¹₀` discrepancy to a relatively closed union of open
pieces retains zero trace. This is the zero-trace step for the cut fill
in Section 11.
-/

public section

open Filter MeasureTheory Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {D E : Set (Vec d)}

private theorem indicator_eventuallyEq {φ : Vec d → ℝ} (hE : IsOpen E) {x : Vec d}
    (hx : x ∈ E) : E.indicator φ =ᶠ[𝓝 x] φ :=
  (show ∀ᶠ y in 𝓝 x, y ∈ E from hE.mem_nhds hx).mono fun _ hy => indicator_of_mem hy _

private theorem indicator_eventuallyEq_zero {φ : Vec d → ℝ}
    (hDE : IsOpen (D \ E)) (hφ : tsupport φ ⊆ D) {x : Vec d} (hx : x ∉ E) :
    E.indicator φ =ᶠ[𝓝 x] 0 := by
  by_cases hxD : x ∈ D
  · have hnear : ∀ᶠ y in 𝓝 x, y ∈ D \ E := hDE.mem_nhds ⟨hxD, hx⟩
    exact hnear.mono fun _ hy => indicator_of_notMem hy.2 _
  · have hφ0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hxD (hφ h))
    refine hφ0.mono fun y hy => ?_
    by_cases hyE : y ∈ E
    · rwa [indicator_of_mem hyE]
    · exact indicator_of_notMem hyE _

/-- A zero-boundary Sobolev function restricts to a zero-boundary function
on a union of components that is open and relatively closed. Both the
value and gradient representatives are preserved. -/
theorem exists_h10_restrict_of_isOpen_sdiff (hE : IsOpen E) (hED : E ⊆ D)
    (hDE : IsOpen (D \ E)) (v : H10Function D) :
    ∃ w : H10Function E, w.toFun = v.toFun ∧ w.grad = v.grad := by
  classical
  let vE := v.toH1Function.restrict hE hED
  let a (n : ℕ) := E.indicator (v.approx n)
  have hsm (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a n) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ E
    · exact (v.approx_smooth n).contDiffAt.congr_of_eventuallyEq (indicator_eventuallyEq hE hx)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (indicator_eventuallyEq_zero hDE (v.approx_support_subset n) hx)
  have hsub (n : ℕ) : tsupport (a n) ⊆ E := by
    intro x hx
    by_contra h
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (indicator_eventuallyEq_zero hDE (v.approx_support_subset n) h)) hx
  have hc (n : ℕ) : HasCompactSupport (a n) := by
    refine (v.approx_hasCompactSupport n).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    exact fun h => hx (by simp only [a, indicator_apply, h, ite_self])
  have ht :
      Tendsto (fun n => eLpNorm (fun x => a n x - vE.toFun x) 2 (volume.restrict E)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v.tendsto_approx
    · intro n
      exact bot_le
    · intro n
      have he : (fun x => a n x - vE.toFun x) =ᵐ[volume.restrict E]
          fun x => v.approx n x - v.toFun x := by
        filter_upwards [ae_restrict_mem hE.measurableSet] with x hx
        simp only [a, vE, H1Function.restrict_toFun, indicator_of_mem hx]
      exact (eLpNorm_congr_ae (p := 2) he).le.trans
        (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hED))
  have htg (i : Fin d) :
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (a n) x (basisVec i) - vE.grad x i)
        2 (volume.restrict E)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (v.tendsto_approx_grad i)
    · intro n
      exact bot_le
    · intro n
      have he : (fun x => fderiv ℝ (a n) x (basisVec i) - vE.grad x i) =ᵐ[volume.restrict E]
          fun x => fderiv ℝ (v.approx n) x (basisVec i) - v.grad x i := by
        filter_upwards [ae_restrict_mem hE.measurableSet] with x hx
        rw [H1Function.restrict_grad, (indicator_eventuallyEq (φ := v.approx n) hE hx).fderiv_eq]
      exact (eLpNorm_congr_ae (p := 2) he).le.trans
        (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hED))
  exact ⟨⟨vE, a, hsm, hc, hsub, ht, htg⟩, H1Function.restrict_toFun _ _ _, H1Function.restrict_grad _ _ _⟩

end IsotropicDrift.Foundations.ConstitutiveCore
