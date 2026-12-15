/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Reconstructing fields from local integral data

In Section 8 the construction uses jointly measurable integrands.
For input presented by the local-integral σ-algebra, a jointly
measurable representative is obtained by differentiation from a
countable family of fixed averaging windows.
-/

public section

open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d : ℕ}

private noncomputable def sampleRadius (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

private theorem sampleRadius_pos (k : ℕ) : 0 < sampleRadius k := pow_pos (by norm_num) _

private theorem sampleRadius_tendsto : Tendsto sampleRadius atTop (𝓝 (0 : ℝ)) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem next_sample_exists (k : ℕ) (x : Vec d) :
    ∃ i, dist x (denseSeq (Vec d) i) < sampleRadius k :=
  (denseRange_denseSeq (Vec d)).exists_dist_lt x (sampleRadius_pos k)

private noncomputable def sampleIndex (k : ℕ) (x : Vec d) : ℕ := by
  classical
  exact Nat.find (next_sample_exists k x)

private theorem sampleIndex_dist (k : ℕ) (x : Vec d) :
    dist x (denseSeq (Vec d) (sampleIndex k x)) < sampleRadius k := by
  classical
  exact Nat.find_spec (next_sample_exists k x)

private noncomputable def sampleWindow (k l : ℕ) : BoundedBorel (univ : Set (Vec d)) :=
  ⟨closedBall (denseSeq (Vec d) l) (sampleRadius k), isClosed_closedBall.measurableSet,
    isBounded_closedBall, subset_univ _⟩

private theorem measurable_window_complement_volume {A : Type*} [MeasurableSpace A]
    {V : A → Set (Vec d)} (hV : MeasurableSet {q : A × Vec d | q.2 ∈ V q.1})
    (C : Set (Vec d)) :
    Measurable (fun a => volume (C \ V a)) := by
  let S := {q : A × Vec d | q.2 ∉ V q.1}
  have hS : MeasurableSet S := hV.compl
  let f := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS
  have hm := hf.lintegral_prod_right' (ν := (volume : Measure (Vec d)).restrict C)
  have he (a : A) : (∫⁻ y in C, f (a, y)) = volume (C \ V a) := by
    have ha : MeasurableSet (V a) :=
      hV.preimage (measurable_const.prodMk measurable_id)
    change ∫⁻ y in C, (V a)ᶜ.indicator (1 : Vec d → ℝ≥0∞) y = _
    rw [lintegral_indicator_one ha.compl, Measure.restrict_apply ha.compl, inter_comm, ← sdiff_eq]
  rwa [show (fun a => ∫⁻ y in C, f (a, y)) = _ from funext he] at hm

private noncomputable def sampleValue {A ι : Type*} (V : A → Set (Vec d))
    (J : A → Vec d → ι → ℝ) (i : ι) (k l : ℕ) (a : A) : ℝ := by
  classical
  let C := (sampleWindow (d := d) k l).1
  exact if volume (C \ V a) = 0 then (volume C).toReal⁻¹ * localIntegrals univ (J a)
      (sampleWindow k l) i else 0

private theorem sampleValue_measurable {A ι : Type*} [MeasurableSpace A] {V : A → Set (Vec d)}
    {J : A → Vec d → ι → ℝ} (hV : MeasurableSet {q : A × Vec d | q.2 ∈ V q.1})
    (hJ : ∀ E i, Measurable (fun a => localIntegrals univ (J a) E i)) (i : ι) (k l : ℕ) :
    Measurable (sampleValue V J i k l) := by
  classical
  unfold sampleValue
  let C := (sampleWindow (d := d) k l).1
  have hs : MeasurableSet {a : A | volume (C \ V a) = 0} :=
    measurableSet_eq_fun (measurable_window_complement_volume hV C) measurable_const
  exact Measurable.piecewise hs (measurable_const.mul (hJ _ i)) measurable_const

private theorem sampleValue_eq_average {A ι : Type*} {V : A → Set (Vec d)}
    {J : A → Vec d → ι → ℝ} (a : A) (i : ι) (k l : ℕ) (hV : MeasurableSet (V a))
    (h : volume ((sampleWindow (d := d) k l).1 \ V a) = 0) :
    sampleValue V J i k l a = ⨍ y in (sampleWindow (d := d) k l).1,
      (V a).indicator (fun z => J a z i) y := by
  classical
  let C := (sampleWindow (d := d) k l).1
  unfold sampleValue
  rw [ite_eq_left h]
  change (volume C).toReal⁻¹ * (∫ y in C, J a y i) =
    ⨍ y in C, (V a).indicator (fun z => J a z i) y
  have hae : ∀ᵐ y ∂volume.restrict C, y ∈ V a := by
    rw [ae_iff]
    change (volume.restrict C) (V a)ᶜ = 0
    rw [Measure.restrict_apply hV.compl, inter_comm, ← sdiff_eq]
    exact h
  have he : (fun y => J a y i) =ᵐ[volume.restrict C] (V a).indicator (fun z => J a z i) := by
    filter_upwards [hae] with y hy
    exact (indicator_of_mem hy (fun z => J a z i)).symm
  rw [← average_congr he, setAverage_eq]
  rfl

private theorem window_subset_eventually {V : Set (Vec d)} (hV : IsOpen V) {x : Vec d}
    (hx : x ∈ V) :
    ∀ᶠ k in atTop, (sampleWindow (d := d) k (sampleIndex k x)).1 ⊆ V := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV x hx
  have hp : ∀ᶠ k in atTop, sampleRadius k < ε / 2 :=
    sampleRadius_tendsto.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hp] with k hk y hy
  let a := denseSeq (Vec d) (sampleIndex k x)
  have hy' : dist y a ≤ sampleRadius k := hy
  have hxa := sampleIndex_dist k x
  have hb : dist y x ≤ dist y a + dist x a := by
    rw [dist_comm x a]
    exact dist_triangle _ _ _
  exact hsub (show dist y x < ε by linarith only [hb, hy', hxa, hk])

/-- Measurable local integrals determine a jointly measurable field
representative on each open observation domain. The fields may have
arbitrary values outside the domain. -/
theorem exists_joint_field_representative {A ι : Type*} [MeasurableSpace A] [Countable ι]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {V : A → Set (Vec d)} {J : A → Vec d → ι → ℝ}
    (hV : ∀ a, IsOpen (V a)) (hVm : MeasurableSet {q : A × Vec d | q.2 ∈ V q.1})
    (hJ : ∀ E i, Measurable (fun a => localIntegrals univ (J a) E i))
    (hLp : ∀ a i, MemLp (fun x => J a x i) p (volume.restrict (V a))) :
    ∃ F : A × Vec d → ι → ℝ, Measurable F ∧
      ∀ a, (fun x => F (a, x)) =ᵐ[volume.restrict (V a)] J a := by
  classical
  let s (i : ι) (k : ℕ) (q : A × Vec d) :=
    sampleValue V J i k (sampleIndex k q.2) q.1
  have hsm (i : ι) (k : ℕ) : Measurable (s i k) := by
    unfold s sampleIndex
    refine Measurable.find (fun l => (sampleValue_measurable hVm hJ i k l).comp measurable_fst)
      (fun l => ?_) (fun q => next_sample_exists k q.2)
    exact measurableSet_lt ((continuous_id.dist continuous_const).measurable.comp measurable_snd)
      measurable_const
  let F (q : A × Vec d) (i : ι) := limsup (fun k => s i k q) atTop
  refine ⟨F, Measurable.of_eval (fun i => Measurable.limsup (hsm i)), fun a => ?_⟩
  have he (i : ι) : (fun x => F (a, x) i) =ᵐ[volume.restrict (V a)] fun x => J a x i := by
    let f := (V a).indicator (fun x => J a x i)
    have hAm := (hV a).measurableSet
    have hf : MemLp f p volume := (memLp_indicator_iff_restrict hAm).mpr (hLp a i)
    have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average (volume : Measure (Vec d))
        (hf.locallyIntegrable hp) 1
    filter_upwards [ae_restrict_of_ae (s := V a) hdiff, ae_restrict_mem hAm] with x hx hxV
    have ht : Tendsto sampleRadius atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨sampleRadius_tendsto, Filter.Eventually.of_forall
          sampleRadius_pos⟩
    let w := fun k => denseSeq (Vec d) (sampleIndex k x)
    have hw : ∀ᶠ k in atTop, x ∈ closedBall (w k) (1 * sampleRadius k) :=
      Filter.Eventually.of_forall (fun k => by
        rw [one_mul]
        exact Metric.mem_closedBall.mpr (sampleIndex_dist k x).le)
    have hlim := hx w sampleRadius ht hw
    have hEq : (fun k => ⨍ y in closedBall (w k) (sampleRadius k), f y) =ᶠ[atTop]
        fun k => s i k (a, x) := by
      filter_upwards [window_subset_eventually (hV a) hxV] with k hk
      have hk₀ : volume ((sampleWindow (d := d) k (sampleIndex k x)).1 \ V a) = 0 := by
        rw [sdiff_eq_empty.mpr hk, measure_empty]
      exact (sampleValue_eq_average a i k (sampleIndex k x) hAm hk₀).symm
    change limsup (fun k => s i k (a, x)) atTop = J a x i
    exact (hlim.congr' hEq).limsup_eq.trans (indicator_of_mem hxV _)
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact funext hx

end IsotropicDrift.Foundations.SweepCore
