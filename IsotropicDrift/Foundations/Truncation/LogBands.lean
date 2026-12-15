/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.Primitive
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Removing the boundary bands

The enlarged intervals are collapsed by the primitive of their complement.
The weighted primitive for an equation test has the same flat intervals
and is also flat on inactive levels of the truncation.
-/

public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace IsotropicDrift.Foundations.Truncation

/-- The union of the individually enlarged boundary intervals. -/
@[expose] def bandUnion {ι : Type*} (a b : ι → ℝ) (ε : ℝ) : Set ℝ :=
  ⋃ i, Icc (a i - ε) (b i + ε)

/-- The logarithmic compression, normalized at a chosen boundary value. -/
@[expose] noncomputable def compression (J : Set ℝ) (t₀ : ℝ) : ℝ → ℝ :=
  activePrimitive Jᶜ (fun _ => 1) t₀

/-- The active levels of either signed upper truncation. -/
@[expose] def activeLevels (J : Set ℝ) (g : ℝ → ℝ) (s k : ℝ) : Set ℝ :=
  Jᶜ ∩ {t | k < s * g t}

variable {ι : Type*} [Finite ι] {a b : ι → ℝ} {ε t₀ : ℝ}

theorem isCompact_bandUnion : IsCompact (bandUnion a b ε) :=
  isCompact_iUnion fun _ => isCompact_Icc

theorem lipschitzWith_compression {J : Set ℝ} (hJ : IsClosed J) :
    LipschitzWith 1 (compression J t₀) :=
  lipschitzWith_activePrimitive hJ.measurableSet.compl measurable_const (by simp) _

theorem monotone_compression {J : Set ℝ} (hJ : IsClosed J) :
    Monotone (compression J t₀) :=
  monotone_activePrimitive hJ.measurableSet.compl measurable_const zero_le_one
    (by simp) (fun _ => zero_le_one) _

theorem isOpen_activeLevels {J : Set ℝ} (hJ : IsClosed J) {g : ℝ → ℝ}
    (hg : Continuous g) (s k : ℝ) : IsOpen (activeLevels J g s k) :=
  hJ.isOpen_compl.inter (isOpen_lt continuous_const (continuous_const.mul hg))

omit [Finite ι] in
/-- The primitive is constant on each interval excluded from its active set. -/
theorem eqOn_activePrimitive_band {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ (bandUnion a b ε)ᶜ) {w : ℝ → ℝ} (hw : Measurable w) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ x, ‖w x‖ ≤ B)
    {i : ι} {y : ℝ} (hy : y ∈ Icc (a i - ε) (b i + ε)) :
    EqOn (activePrimitive S w t₀) (fun _ => activePrimitive S w t₀ y)
      (Icc (a i - ε) (b i + ε)) := by
  intro x hx
  apply activePrimitive_eq_of_disjoint hS hw hB hb
  exact Set.disjoint_left.mpr fun z hz hzS =>
    hsub hzS (mem_iUnion.mpr ⟨i, uIcc_subset_Icc hy hx hz⟩)

omit [Finite ι] in
private theorem inactive_segment_of_mem_band {S : Set ℝ} (hsub : S ⊆ (bandUnion a b ε)ᶜ)
    (hab : ∀ i, a i ≤ b i) (hε : 0 < ε) {x : ℝ} (hx : x ∈ bandUnion a b ε) :
    (∃ y > x, Disjoint (Icc x y) S) ∨ (∃ y < x, Disjoint (Icc y x) S) := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hi' : a i - ε < b i + ε := by linarith only [hab i, hε]
  if h : x < b i + ε then
    exact Or.inl ⟨_, h, Set.disjoint_left.mpr fun z hz hs =>
      hsub hs (mem_iUnion.mpr ⟨i, hi.1.trans hz.1, hz.2⟩)⟩
  else
    exact Or.inr ⟨_, hi'.trans_le (le_of_not_gt h), Set.disjoint_left.mpr fun z hz hs =>
      hsub hs (mem_iUnion.mpr ⟨i, hz.1, hz.2.trans hi.2⟩)⟩

/-- The compression has derivative one exactly on the active levels. -/
theorem deriv_compression (hab : ∀ i, a i ≤ b i) (hε : 0 < ε) (t : ℝ) :
    deriv (compression (bandUnion a b ε) t₀) t =
      (bandUnion a b ε)ᶜ.indicator (fun _ => 1) t := by
  have hJ := (isCompact_bandUnion (a := a) (b := b) (ε := ε)).isClosed
  by_cases ha : t ∈ bandUnion a b ε
  · rw [indicator_of_notMem (notMem_compl_iff.mpr ha)]
    exact deriv_activePrimitive_eq_zero hJ.measurableSet.compl measurable_const zero_le_one
      (by simp) (inactive_segment_of_mem_band Subset.rfl hab hε ha)
  · have ht : t ∈ (bandUnion a b ε)ᶜ := ha
    rw [indicator_of_mem ht]
    exact (hasDerivAt_activePrimitive hJ.isOpen_compl continuous_const zero_le_one
      (by simp) ht).deriv

/-- The derivative of the weighted test primitive retains the weight on exactly
the exterior levels above the signed threshold. -/
theorem deriv_weighted_activeLevels (hab : ∀ i, a i ≤ b i) (hε : 0 < ε)
    {g : ℝ → ℝ} (hg : Continuous g) (hmono : Monotone g)
    {s k : ℝ} (hs : s = 1 ∨ s = -1)
    {w : ℝ → ℝ} (hw : Continuous w) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖w x‖ ≤ B)
    (t : ℝ) :
    let S := activeLevels (bandUnion a b ε) g s k
    deriv (activePrimitive S w t₀) t = S.indicator w t := by
  intro S
  have hJ := (isCompact_bandUnion (a := a) (b := b) (ε := ε)).isClosed
  have hS : IsOpen S := isOpen_activeLevels hJ hg s k
  by_cases ht : t ∈ S
  · rw [indicator_of_mem ht]
    exact (hasDerivAt_activePrimitive hS hw hB hb ht).deriv
  rw [indicator_of_notMem ht]
  apply deriv_activePrimitive_eq_zero hS.measurableSet hw.measurable hB hb
  by_cases hJt : t ∈ bandUnion a b ε
  · exact inactive_segment_of_mem_band inter_subset_left hab hε hJt
  have hlt : s * g t ≤ k := le_of_not_gt fun hh => ht ⟨hJt, hh⟩
  rcases hs with rfl | rfl
  · refine Or.inr ⟨t - 1, by linarith, Set.disjoint_left.mpr fun x hxt hxS => ?_⟩
    have hh : k < 1 * g x := hxS.2
    rw [one_mul] at hh hlt
    exact (not_lt_of_ge ((hmono hxt.2).trans hlt)) hh
  · refine Or.inl ⟨t + 1, by linarith, Set.disjoint_left.mpr fun x hxt hxS => ?_⟩
    have hh : k < -1 * g x := hxS.2
    rw [neg_one_mul] at hh hlt
    exact (not_lt_of_ge ((neg_le_neg (hmono hxt.1)).trans hlt)) hh

/-- The removed length between any two levels is bounded by the measure of
the whole union of excluded bands. -/
theorem sub_le_measure_add_compression_sub {J : Set ℝ} (hJ : IsCompact J)
    {x y : ℝ} (hxy : x ≤ y) :
    y - x ≤ (volume J).toReal + (compression J t₀ y - compression J t₀ x) := by
  rw [compression,
    activePrimitive_sub hJ.measurableSet.compl measurable_const zero_le_one (by simp),
    intervalIntegral.integral_of_le hxy, integral_indicator hJ.measurableSet.compl,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Measure.restrict_apply hJ.measurableSet.compl, inter_comm Jᶜ]
  have hv : volume (Ioc x y ∩ Jᶜ) + volume (Ioc x y ∩ J) = volume (Ioc x y) := by
    rw [add_comm]
    exact measure_inter_add_sdiff (μ := volume) (Ioc x y) hJ.measurableSet
  have hfin : volume (Ioc x y) ≠ ∞ := measure_Ioc_lt_top.ne
  have hfin₁ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left : volume (Ioc x y ∩ Jᶜ) ≤ _)
  have hfin₂ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left : volume (Ioc x y ∩ J) ≤ _)
  have hreal := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_add hfin₁ hfin₂, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
    at hreal
  have hbound := ENNReal.toReal_mono hJ.measure_lt_top.ne
    (measure_mono inter_subset_right : volume (Ioc x y ∩ J) ≤ volume J)
  linarith only [hreal, hbound]

end IsotropicDrift.Foundations.Truncation
