/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primitives on active levels

The compression of logarithmic values and the weighted equation test are
interval primitives of continuous weights restricted to open sets of levels.
-/

public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace IsotropicDrift.Foundations.Truncation

/-- Integrate a weight only on the active set of levels. -/
@[expose] noncomputable def activePrimitive (S : Set ℝ) (w : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ∫ r in t₀..t, S.indicator w r

private theorem intervalIntegrable_indicator_of_bound {S : Set ℝ} {w : ℝ → ℝ}
    (hS : MeasurableSet S) (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, ‖w x‖ ≤ B)
    (a b : ℝ) : IntervalIntegrable (S.indicator w) volume a b := by
  refine (intervalIntegrable_const (c := B)).mono_fun
    ((hw.indicator hS).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  change ‖S.indicator w x‖ ≤ ‖B‖
  rw [Real.norm_of_nonneg hB]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact h x
  · rw [indicator_of_notMem hx, norm_zero]
    exact hB

/-- Differences of values of the primitive are the integrals over the corresponding intervals. -/
theorem activePrimitive_sub {S : Set ℝ} {w : ℝ → ℝ}
    (hS : MeasurableSet S) (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, ‖w x‖ ≤ B)
    (t₀ a b : ℝ) :
    activePrimitive S w t₀ b - activePrimitive S w t₀ a = ∫ r in a..b, S.indicator w r := by
  rw [activePrimitive, activePrimitive,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_indicator_of_bound hS hw hB h t₀ a)
      (intervalIntegrable_indicator_of_bound hS hw hB h a b)]
  exact add_sub_cancel_left _ _

/-- A bounded weight gives a globally Lipschitz primitive. -/
theorem lipschitzWith_activePrimitive {S : Set ℝ} {w : ℝ → ℝ} {B : ℝ≥0}
    (hS : MeasurableSet S) (hw : Measurable w) (h : ∀ x, ‖w x‖ ≤ B) (t₀ : ℝ) :
    LipschitzWith B (activePrimitive S w t₀) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_eq_norm, activePrimitive_sub hS hw B.coe_nonneg h t₀ b a, Real.dist_eq]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact h x
  · rw [indicator_of_notMem hx, norm_zero]
    exact B.coe_nonneg

/-- Nonnegative weights give monotone primitives. -/
theorem monotone_activePrimitive {S : Set ℝ} {w : ℝ → ℝ}
    (hS : MeasurableSet S) (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, ‖w x‖ ≤ B)
    (hpos : ∀ x, 0 ≤ w x) (t₀ : ℝ) :
    Monotone (activePrimitive S w t₀) := by
  intro a b hab
  apply sub_nonneg.mp
  rw [activePrimitive_sub hS hw hB h]
  exact intervalIntegral.integral_nonneg_of_forall hab
    (fun x => indicator_nonneg (fun x _ => hpos x) _)

/-- If the interval between two levels misses the active set, the primitive has equal values. -/
theorem activePrimitive_eq_of_disjoint {S : Set ℝ} {w : ℝ → ℝ}
    (hS : MeasurableSet S) (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, ‖w x‖ ≤ B)
    {t₀ a b : ℝ} (hdisj : Disjoint (uIcc a b) S) :
    activePrimitive S w t₀ b = activePrimitive S w t₀ a := by
  apply sub_eq_zero.mp
  rw [activePrimitive_sub hS hw hB h]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_).trans ?_
  · exact indicator_of_notMem (fun hs => Set.disjoint_left.mp hdisj hx hs) _
  · simp only [intervalIntegral.integral_zero]

/-- At an interior active level the derivative is the weight. -/
theorem hasDerivAt_activePrimitive {S : Set ℝ} {w : ℝ → ℝ}
    (hS : IsOpen S) (hw : Continuous w) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, ‖w x‖ ≤ B)
    {t₀ x : ℝ} (hx : x ∈ S) :
    HasDerivAt (activePrimitive S w t₀) (w x) x := by
  have hlocal : S.indicator w =ᶠ[𝓝 x] w :=
    (hS.eventually_mem hx).mono fun _ hy => indicator_of_mem hy _
  have hcont : ContinuousAt (S.indicator w) x := hw.continuousAt.congr hlocal.symm
  have hd := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_indicator_of_bound hS.measurableSet hw.measurable hB h t₀ x)
    (hw.measurable.indicator hS.measurableSet).stronglyMeasurable.stronglyMeasurableAtFilter
    hcont
  rwa [indicator_of_mem hx] at hd

private theorem deriv_eq_zero_of_right_const {f : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝[≥] x] (fun _ => f x)) : deriv f x = 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x),
      h.derivWithin_eq_of_mem self_mem_Ici]
    exact congrFun (derivWithin_const _ _) x
  · exact deriv_zero_of_not_differentiableAt hd

private theorem deriv_eq_zero_of_left_const {f : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝[≤] x] (fun _ => f x)) : deriv f x = 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x),
      h.derivWithin_eq_of_mem self_mem_Iic]
    exact congrFun (derivWithin_const _ _) x
  · exact deriv_zero_of_not_differentiableAt hd

/-- A closed segment of inactive levels to either side forces derivative zero
at its endpoint. This includes a nondifferentiable breakpoint. -/
theorem deriv_activePrimitive_eq_zero {S : Set ℝ} {w : ℝ → ℝ}
    (hS : MeasurableSet S) (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, ‖w x‖ ≤ B)
    {t₀ x : ℝ}
    (hflat : (∃ y > x, Disjoint (Icc x y) S) ∨ (∃ y < x, Disjoint (Icc y x) S)) :
    deriv (activePrimitive S w t₀) x = 0 := by
  rcases hflat with ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩
  · apply deriv_eq_zero_of_right_const
    apply eventually_nhdsWithin_iff.2
    filter_upwards [gt_mem_nhds hy] with z hz hxz
    apply activePrimitive_eq_of_disjoint hS hw hB h
    rw [uIcc_of_le hxz]
    exact hxy.mono_left (Icc_subset_Icc_right hz.le)
  · apply deriv_eq_zero_of_left_const
    apply eventually_nhdsWithin_iff.2
    filter_upwards [lt_mem_nhds hy] with z hz hxz
    apply activePrimitive_eq_of_disjoint hS hw hB h
    rw [uIcc_comm, uIcc_of_le hxz]
    exact hxy.mono_left (Icc_subset_Icc_left hz.le)

end IsotropicDrift.Foundations.Truncation
