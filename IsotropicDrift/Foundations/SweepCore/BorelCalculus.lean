/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Parametrised integrals, derivatives and finite sums

The measurability argument of Section 8 says that, once the swept
balls are fixed, every step is an integral of jointly Borel
integrands. These are the corresponding general statements: integrals
over a jointly measurable family of sets, derivatives in the space
variable of a family of differentiable functions, and finite sums
whose index set depends on the point.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.SweepCore

open PDE

variable {A : Type*} [MeasurableSpace A] {d : ℕ}

/-- The volume of a jointly measurable family of sets is measurable. -/
theorem measurable_volume_family {S : A → Set (Vec d)}
    (hS : MeasurableSet {q : A × Vec d | q.2 ∈ S q.1}) :
    Measurable (fun a => volume (S a)) :=
  measurable_measure_prodMk_left (ν := (volume : Measure (Vec d))) hS

/-- A section of a jointly measurable family is measurable. -/
theorem measurableSet_family_section {S : A → Set (Vec d)}
    (hS : MeasurableSet {q : A × Vec d | q.2 ∈ S q.1}) (a : A) : MeasurableSet (S a) :=
  hS.preimage (measurable_const.prodMk measurable_id : Measurable fun x : Vec d => (a, x))

/-- A Bochner integral over a jointly measurable family of sets is a
measurable function of the parameter. No integrability is needed. -/
theorem measurable_setIntegral_family {S : A → Set (Vec d)}
    (hS : MeasurableSet {q : A × Vec d | q.2 ∈ S q.1}) {f : A × Vec d → ℝ} (hf : Measurable f) :
    Measurable (fun a => ∫ y in S a, f (a, y)) := by
  have h := (hf.indicator hS).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))
  have he (a : A) : (∫ y, {q : A × Vec d | q.2 ∈ S q.1}.indicator f (a, y)) =
      ∫ y in S a, f (a, y) := by
    rw [← integral_indicator (measurableSet_family_section hS a)]
    rfl
  simpa only [he] using h.measurable

/-- A lower integral over a jointly measurable family of sets is a
measurable function of the parameter. -/
theorem measurable_lintegral_family {S : A → Set (Vec d)}
    (hS : MeasurableSet {q : A × Vec d | q.2 ∈ S q.1}) {f : A × Vec d → ℝ≥0∞}
    (hf : Measurable f) : Measurable (fun a => ∫⁻ y in S a, f (a, y)) := by
  have h := (hf.indicator hS).lintegral_prod_right' (ν := (volume : Measure (Vec d)))
  have he (a : A) : (∫⁻ y, {q : A × Vec d | q.2 ∈ S q.1}.indicator f (a, y)) =
      ∫⁻ y in S a, f (a, y) := by
    rw [← lintegral_indicator (measurableSet_family_section hS a)]
    rfl
  simpa only [he] using h

/-- The derivative in a fixed direction of a jointly measurable family of
differentiable functions is jointly measurable. -/
theorem measurable_family_fderiv_apply {g : A × Vec d → ℝ} (hg : Measurable g)
    (hdiff : ∀ a, Differentiable ℝ (fun x => g (a, x))) (v : Vec d) :
    Measurable (fun q : A × Vec d => fderiv ℝ (fun x => g (q.1, x)) q.2 v) := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let D (n : ℕ) (q : A × Vec d) : ℝ := (t n)⁻¹ * (g (q.1, q.2 + t n • v) - g q)
  have hD (n : ℕ) : Measurable (D n) := by
    have hm : Measurable fun q : A × Vec d => (q.1, q.2 + t n • v) :=
      measurable_fst.prodMk (measurable_snd.add_const _)
    exact ((hg.comp hm).sub hg).const_mul _
  have ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (show 0 < t n by positivity).ne'⟩
  refine measurable_of_tendsto_metrizable hD (tendsto_pi_nhds.mpr fun q => ?_)
  obtain ⟨a, x⟩ := q
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf : HasFDerivAt (fun y => g (a, y)) (fderiv ℝ (fun y => g (a, y)) x)
      (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (hdiff a x).hasFDerivAt
  have h := (hf.comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero.comp ht
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, D]

/-- A sum over a countable index with, at each point, only finitely many
nonzero terms is measurable. -/
theorem measurable_finsum_countable {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {f : ι → X → ℝ} (hf : ∀ i, Measurable (f i))
    (hfin : ∀ x, (Function.support fun i => f i x).Finite) :
    Measurable (fun x => ∑ᶠ i, f i x) := by
  classical
  have : Measurable (fun x => ∑ᶠ i, f i x) := by
    refine measurable_of_tendsto_metrizable' (u := (atTop : Filter (Finset ι)))
      (f := fun s x => ∑ i ∈ s, f i x) (fun s => Finset.measurable_fun_sum s fun i _ => hf i)
      (tendsto_pi_nhds.mpr fun x => ?_)
    apply tendsto_atTop_of_eventually_const (i₀ := (hfin x).toFinset)
    intro s hs
    refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
    exact hs ((hfin x).mem_toFinset.mpr hi)
  exact this

end IsotropicDrift.Foundations.SweepCore

end
