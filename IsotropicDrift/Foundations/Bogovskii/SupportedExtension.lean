/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.ZeroBoundary
public import PDEFoundation.Sobolev.W1p.Closure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Literal zero extensions at general exponent

Use the same smooth approximants on the larger open set
and the existing closedness of weak gradients under (L^p) convergence.
-/

public section

open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Supported smooth approximation permits extension by literal zero,
of both the value and the weak gradient, to any enclosing open set. -/
theorem exists_zeroExtend_supported {d : ℕ} {U V : Set (Vec d)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hV : IsOpen V) (hU : IsOpen U) (hUV : U ⊆ V)
    (u : W1pFunction U p) (h : u.HasSupportedSmoothApproximation) :
    ∃ v : W1pFunction V p, v.HasSupportedSmoothApproximation ∧
      v.toFun = U.indicator u.toFun ∧ v.grad = U.indicator u.grad := by
  obtain ⟨h⟩ := h
  let v := U.indicator u.toFun
  let g := U.indicator u.grad
  have hμ : (volumeOn V).restrict U = volumeOn U := by
    rw [volumeOn, Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr hUV]
  have hv : MemLp v p (volumeOn V) := (memLp_indicator_iff_restrict hU.measurableSet).mpr
    (hμ.symm ▸ u.memLp)
  have hg (i : Fin d) : (fun x => g x i) = U.indicator (fun x => u.grad x i) := by
    funext x
    by_cases hx : x ∈ U <;> simp [g, hx]
  have hgm (i : Fin d) : MemLp (fun x => g x i) p (volumeOn V) := by
    rw [hg, memLp_indicator_iff_restrict hU.measurableSet, hμ]
    exact u.gradMemLp i
  let z (n : ℕ) :=
    W1pFunction.ofContDiff hV ((h.approx_smooth n).of_le (by simp)) (h.approx_hasCompactSupport n) p
  have hval : Tendsto (fun n => eLpNorm ((z n).toFun - v) p (volumeOn V)) atTop (𝓝 0) := by
    have he (n : ℕ) : (z n).toFun - v = U.indicator (h.approx n - u.toFun) := by
      funext x
      change h.approx n x - v x = _
      by_cases hx : x ∈ U
      · simp only [v, indicator_of_mem hx, Pi.sub_apply]
      · have hx' : h.approx n x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hh => hx (h.approx_tsupport_subset n hh))
        simp only [v, indicator_of_notMem hx, hx', sub_zero]
    simp_rw [he, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet, hμ]
    exact h.tendsto_value
  have hgrad (i : Fin d) :
      Tendsto (fun n => eLpNorm (fun x => (z n).grad x i - g x i) p (volumeOn V)) atTop (𝓝 0) := by
    have he (n : ℕ) : (fun x => (z n).grad x i - g x i) =
        U.indicator (fun x => fderiv ℝ (h.approx n) x (basisVec i) - u.grad x i) := by
      funext x
      have he' : g x i = U.indicator (fun y => u.grad y i) x := congrFun (hg i) x
      change fderiv ℝ (h.approx n) x (basisVec i) - g x i = _
      rw [he']
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx]
      · have hx' := fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := h.approx n)
          (fun hh => hx (h.approx_tsupport_subset n hh))
        simp only [hx', zero_apply, indicator_of_notMem hx, sub_zero]
    simp_rw [he, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet, hμ]
    exact h.tendsto_grad i
  let w : W1pFunction V p := ⟨v, g, hv, hgm,
    HasWeakGradientOn.of_tendsto_eLpNorm hv hgm (fun n => (z n).memLp) (fun n => (z n).gradMemLp)
      (fun n => (z n).hasWeakGradient) hval hgrad⟩
  have hw : w.HasSupportedSmoothApproximation :=
    ⟨⟨h.approx, h.approx_smooth, h.approx_hasCompactSupport,
      fun n => (h.approx_tsupport_subset n).trans hUV, hval, hgrad⟩⟩
  exact ⟨w, hw, rfl, rfl⟩

end IsotropicDrift.Foundations.Bogovskii
