/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Jointly measurable representatives of data read through local integrals

A family of functions, integrable on a fixed Borel set `U` and whose integrals over bounded Borel
sets depend measurably on a parameter, has a representative on `U` which is jointly measurable in
the parameter and the point. It is the limit of the averages over the cubes of a dyadic grid.
-/

public section

open Set Filter MeasureTheory Metric PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private noncomputable def gridIndex (k : ℕ) (y : Vec d) : Fin d → ℤ :=
  fun i => ⌊y i / (2⁻¹ : ℝ) ^ k⌋

private noncomputable def gridCenter (d : ℕ) (k : ℕ) (m : Fin d → ℤ) : Vec d :=
  fun i => (m i : ℝ) * (2⁻¹ : ℝ) ^ k

private theorem measurable_gridIndex (k : ℕ) : Measurable (gridIndex (d := d) k) :=
  measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).div_const _).floor

private theorem mem_closedBall_gridCenter (k : ℕ) (y : Vec d) :
    y ∈ closedBall (gridCenter d k (gridIndex k y)) (1 * (2⁻¹ : ℝ) ^ k) := by
  have hr : 0 < (2⁻¹ : ℝ) ^ k := by positivity
  rw [one_mul, mem_closedBall, dist_pi_le_iff hr.le]
  intro i
  have h₁ := (le_div_iff₀ hr).mp (Int.floor_le (y i / (2⁻¹ : ℝ) ^ k))
  have h₂ := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (y i / (2⁻¹ : ℝ) ^ k))
  rw [Real.dist_eq, abs_le]
  change -((2⁻¹ : ℝ) ^ k) ≤ y i - (⌊y i / (2⁻¹ : ℝ) ^ k⌋ : ℝ) * (2⁻¹ : ℝ) ^ k ∧
    y i - (⌊y i / (2⁻¹ : ℝ) ^ k⌋ : ℝ) * (2⁻¹ : ℝ) ^ k ≤ (2⁻¹ : ℝ) ^ k
  constructor
  · linarith only [h₁, hr]
  · linarith only [h₂]

private def gridBall (d : ℕ) (k : ℕ) (m : Fin d → ℤ) : Set (Vec d) :=
  closedBall (gridCenter d k m) ((2⁻¹ : ℝ) ^ k)

private noncomputable def gridAverage {X : Type*} (g : X → Vec d → ℝ) (U : Set (Vec d))
    (k : ℕ) (x : X) (m : Fin d → ℤ) : ℝ :=
  (volume.real (gridBall d k m))⁻¹ * ∫ y in gridBall d k m ∩ U, g x y

private theorem measurable_gridAverage_center {X : Type*} [MeasurableSpace X]
    (g : X → Vec d → ℝ) {U : Set (Vec d)} (hU : MeasurableSet U)
    (hread : ∀ E : BoundedBorel (univ : Set (Vec d)), Measurable fun x => ∫ y in E.val, g x y)
    (k : ℕ) (m : Fin d → ℤ) : Measurable fun x => gridAverage g U k x m := by
  have hb : MeasurableSet (gridBall d k m ∩ U) ∧ Bornology.IsBounded (gridBall d k m ∩ U) ∧
      gridBall d k m ∩ U ⊆ (univ : Set (Vec d)) :=
    ⟨MeasurableSet.inter (isClosed_closedBall.measurableSet) hU,
      Bornology.IsBounded.subset (isBounded_closedBall) inter_subset_left, subset_univ _⟩
  have h1 : Measurable fun x => ∫ y in gridBall d k m ∩ U, g x y :=
    hread ⟨gridBall d k m ∩ U, hb⟩
  unfold gridAverage
  exact Measurable.const_mul h1 _

private theorem measurable_countable_eval {X M : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [Countable M] [MeasurableSingletonClass M] {Y : Type*} [MeasurableSpace Y]
    (F : M → X → ℝ) (hF : ∀ m, Measurable (F m)) (idx : Y → M) (hidx : Measurable idx) :
    Measurable fun p : X × Y => F (idx p.2) p.1 := by
  have h : Measurable fun q : X × M => F q.2 q.1 := measurable_from_prod_countable_left hF
  exact h.comp (measurable_fst.prodMk (hidx.comp measurable_snd))

private theorem measurable_gridAverage {X : Type*} [MeasurableSpace X]
    (g : X → Vec d → ℝ) {U : Set (Vec d)} (hU : MeasurableSet U)
    (hread : ∀ E : BoundedBorel (univ : Set (Vec d)), Measurable fun x => ∫ y in E.val, g x y)
    (k : ℕ) : Measurable fun p : X × Vec d => gridAverage g U k p.1 (gridIndex k p.2) :=
  measurable_countable_eval (fun m x => gridAverage g U k x m)
    (measurable_gridAverage_center g hU hread k) (gridIndex k) (measurable_gridIndex k)

private theorem tendsto_gridAverage {X : Type*} (g : X → Vec d → ℝ) {U : Set (Vec d)}
    (hU : MeasurableSet U) (x : X) (hint : IntegrableOn (g x) U) :
    ∀ᵐ y ∂(volume : Measure (Vec d)),
      Tendsto (fun k => gridAverage g U k x (gridIndex k y)) atTop (𝓝 (U.indicator (g x) y)) := by
  have hloc : LocallyIntegrable (U.indicator (g x)) volume :=
    ((integrable_indicator_iff hU).mpr hint).locallyIntegrable
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure (Vec d)))
    hloc 1] with y hy
  have hδ : Tendsto (fun k : ℕ => (2⁻¹ : ℝ) ^ k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num), Eventually.of_forall fun k => ?_⟩
    exact pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k
  have h := hy (fun k => gridCenter d k (gridIndex k y)) (fun k => (2⁻¹ : ℝ) ^ k) hδ
    (Eventually.of_forall fun k => mem_closedBall_gridCenter k y)
  refine h.congr fun k => ?_
  rw [setAverage_eq, smul_eq_mul, setIntegral_indicator hU]
  rfl

/-- A jointly measurable representative on `U` of a measurable family of functions integrable on
`U`. -/
theorem exists_fill_borel_representative {X : Type*} [MeasurableSpace X]
    (g : X → Vec d → ℝ) {U : Set (Vec d)} (hU : MeasurableSet U)
    (hread : ∀ E : BoundedBorel (univ : Set (Vec d)), Measurable fun x => ∫ y in E.val, g x y)
    (hint : ∀ x, IntegrableOn (g x) U) :
    ∃ G : X × Vec d → ℝ, Measurable G ∧
      ∀ x, (fun y => G (x, y)) =ᵐ[volume] U.indicator (g x) := by
  refine ⟨fun p => limUnder atTop fun k => gridAverage g U k p.1 (gridIndex k p.2),
    (StronglyMeasurable.limUnder fun k =>
      (measurable_gridAverage g hU hread k).stronglyMeasurable).measurable, fun x => ?_⟩
  filter_upwards [tendsto_gridAverage g hU x (hint x)] with y hy
  exact hy.limUnder_eq

/-- The integrals over bounded Borel sets of a component of the input field are measurable. -/
theorem measurable_fields_read {X : Type*} [MeasurableSpace X] {ι : Type*}
    {w : X → Vec d → ι → ℝ} (hw : Measurable[_, fieldsSigma ι] w)
    (E : BoundedBorel (univ : Set (Vec d))) (i : ι) :
    Measurable fun x => ∫ y in E.val, w x y i := by
  have h : @Measurable (Vec d → ι → ℝ) ℝ (fieldsSigma ι) _
      (fun u => localIntegrals (univ : Set (Vec d)) u E i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply E).comp
      (comap_measurable (localIntegrals (ι := ι) (univ : Set (Vec d)))))
  exact h.comp hw

/-- Local integrals of an output which has a jointly measurable representative are measurable. -/
theorem measurable_setIntegral_of_representative {X : Type*} [MeasurableSpace X]
    {out : X → Vec d → ℝ} {G : X × Vec d → ℝ} (hG : Measurable G)
    (h : ∀ x, out x =ᵐ[volume] fun y => G (x, y)) (E : Set (Vec d)) :
    Measurable fun x => ∫ y in E, out x y := by
  have he : (fun x => ∫ y in E, out x y) = fun x => ∫ y in E, G (x, y) :=
    funext fun x => integral_congr_ae (ae_restrict_of_ae (h x))
  rw [he]
  exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict E)
    hG.stronglyMeasurable).measurable

end IsotropicDrift.Construction

end
