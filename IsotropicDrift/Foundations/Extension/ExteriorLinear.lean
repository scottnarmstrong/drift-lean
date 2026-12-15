/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorAverage

/-!
# Linearity and representative invariance of E.6

Section 4 of an earlier version. The localized fill is a linear operation on
data restricted to the observation patch. Modification on null sets of
that patch has no effect on the filled values in the obstacle.
-/

public section

open MeasureTheory Set PDE Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {E U V : Set (Vec d)} {η u v : Vec d → ℝ}

/-- The averaging formula is homogeneous for real scalars. -/
theorem exteriorFill_smul (r : ℝ) :
    exteriorFill E η (r • u) = r • exteriorFill E η u := by
  funext x
  by_cases hx : x ∈ closure E
  · simp only [exteriorFill, ite_eq_left hx, Pi.smul_apply]
  · simp only [exteriorFill, ite_eq_right hx, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ r]
    rw [integral_const_mul, mul_div_assoc]

/-- Positive normalizing mass on the obstacle makes the fill preserve constants. -/
theorem exteriorFill_const (a : ℝ)
    (hmass : ∀ x ∈ U \ closure E, 0 < exteriorMass E η x) :
    EqOn (exteriorFill E η (fun _ => a)) (fun _ => a) U := by
  intro x hx
  by_cases hc : x ∈ closure E
  · simp only [exteriorFill, ite_eq_left hc]
  · simp only [exteriorFill, ite_eq_right hc, integral_mul_const]
    change (exteriorMass E η x * a) / exteriorMass E η x = a
    field_simp [(hmass x ⟨hx, hc⟩).ne']

/-- The exterior fill commutes with subtraction for data integrable on its
averaging balls. This is the linearity used in Sobolev approximation. -/
theorem exteriorFill_sub_on (hne : E.Nonempty) (hη : Continuous η)
    (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    (hu : ∀ x ∈ U \ closure E, IntegrableOn u (euclideanBall x (3 * exteriorDepth E x) ∩ E))
    (hv : ∀ x ∈ U \ closure E, IntegrableOn v (euclideanBall x (3 * exteriorDepth E x) ∩ E)) :
    EqOn (exteriorFill E η (u - v)) (exteriorFill E η u - exteriorFill E η v) U := by
  intro x hx
  by_cases hxc : x ∈ closure E
  · simp only [exteriorFill, ite_eq_left hxc, Pi.sub_apply]
  · have ht := exteriorDepth_pos hne hxc
    have hxO : x ∈ U \ closure E := ⟨hx, hxc⟩
    simp only [exteriorFill, ite_eq_right hxc, Pi.sub_apply]
    rw [integral_exteriorWeight_mul_eq_inter ht hzero (fun y => u y - v y),
      integral_exteriorWeight_mul_eq_inter ht hzero u,
      integral_exteriorWeight_mul_eq_inter ht hzero v]
    simp only [mul_sub]
    rw [integral_sub (integrableOn_exteriorWeight_mul (E := E) (x := x) hη hbounds (hu x hxO))
      (integrableOn_exteriorWeight_mul (E := E) (x := x) hη hbounds (hv x hxO)), sub_div]

/-- Additivity on the target for data integrable on the averaging balls. -/
theorem exteriorFill_add_on (hne : E.Nonempty) (hη : Continuous η)
    (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    (hu : ∀ x ∈ U \ closure E, IntegrableOn u (euclideanBall x (3 * exteriorDepth E x) ∩ E))
    (hv : ∀ x ∈ U \ closure E, IntegrableOn v (euclideanBall x (3 * exteriorDepth E x) ∩ E)) :
    EqOn (exteriorFill E η (u + v)) (exteriorFill E η u + exteriorFill E η v) U := by
  have h := exteriorFill_sub_on hne hη hbounds hzero hu (fun x hx => (hv x hx).neg)
  have hneg : exteriorFill E η (-v) = -exteriorFill E η v := by
    simpa only [neg_one_smul] using (exteriorFill_smul (E := E) (η := η) (u := v) (-1))
  simpa only [hneg, sub_neg_eq_add] using h

/-- On the open obstacle the fill is pointwise invariant under changes of
data on a set of zero measure in its observation ball. -/
theorem exteriorFill_eq_of_ae_eq_on_ball {x : Vec d} (hne : E.Nonempty)
    (hx : x ∉ closure E) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    (h : u =ᵐ[volumeOn (euclideanBall x (3 * exteriorDepth E x) ∩ E)] v) :
    exteriorFill E η u x = exteriorFill E η v x := by
  have ht := exteriorDepth_pos hne hx
  simp only [exteriorFill, ite_eq_right hx, integral_exteriorWeight_mul_eq_inter ht hzero]
  rw [integral_congr_ae (h.mono fun y hy => congrArg (exteriorWeight E η x y * ·) hy)]

/-- Data equal almost everywhere on the observation patch give fills equal
almost everywhere on the whole target, including the exterior part. -/
theorem exteriorFill_ae_eq_of_ae_eq (hne : E.Nonempty) (hE : IsOpen E)
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (hfront : volume (frontier E) = 0) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    (hobs : ∀ x ∈ U \ closure E, euclideanBall x (3 * exteriorDepth E x) ⊆ V)
    (h : u =ᵐ[volumeOn (V ∩ E)] v) :
    exteriorFill E η u =ᵐ[volumeOn U] exteriorFill E η v := by
  have hf : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ frontier E := (compl_mem_ae_iff.mpr hfront)
  have hdata : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V ∩ E → u x = v x :=
    (ae_restrict_iff' (hV.inter hE.measurableSet)).mp h
  filter_upwards [ae_restrict_of_ae hf, ae_restrict_of_ae hdata, ae_restrict_mem hU]
    with x hxf hxd hx
  by_cases hxE : x ∈ E
  · rw [exteriorFill_eq hxE, exteriorFill_eq hxE]
    exact hxd ⟨hUV hx, hxE⟩
  · have hxc : x ∉ closure E := fun hc => hxf (hE.frontier_eq.symm ▸ ⟨hc, hxE⟩)
    exact exteriorFill_eq_of_ae_eq_on_ball hne hxc hzero
      (h.filter_mono (ae_mono (Measure.restrict_mono
        (inter_subset_inter_left _ (hobs x ⟨hx, hxc⟩)) le_rfl)))

/-- The localized value estimate holds for arbitrary Sobolev representatives.
A Borel modification of the input gives exactly the same values on the open obstacle. -/
theorem eLpNorm_exteriorFill_obstacle_le_of_memLp
    (hne : E.Nonempty) (hE : MeasurableSet E) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hη : Continuous η) (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hone : EqOn η 1 (euclideanBall 0 2)) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal)
    (hobs : ∀ x ∈ U \ closure E, euclideanBall x (3 * exteriorDepth E x) ⊆ V)
    {p : ℝ} (hp : 1 < p) (hu : MemLp u (ENNReal.ofReal p) (volumeOn (V ∩ E))) :
    eLpNorm (exteriorFill E η u) (ENNReal.ofReal p) (volumeOn (U \ closure E)) ≤
      (ENNReal.ofReal ((6 : ℝ) ^ d / θ) *
        ENNReal.ofReal (2 * (((3 : ℝ) ^ d * p / (p - 1)) ^ (1 / p)))) *
        eLpNorm u (ENNReal.ofReal p) (volumeOn (V ∩ E)) := by
  let u' := hu.aestronglyMeasurable.mk u
  have hmeas : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : u =ᵐ[volumeOn (V ∩ E)] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hfill : exteriorFill E η u =ᵐ[volumeOn (U \ closure E)] exteriorFill E η u' := by
    apply ae_restrict_of_forall_mem (hU.diff isClosed_closure.measurableSet)
    intro x hx
    exact exteriorFill_eq_of_ae_eq_on_ball hne hx.2 hzero
      (hae.filter_mono (ae_mono (Measure.restrict_mono
        (inter_subset_inter_left _ (hobs x hx)) le_rfl)))
  rw [eLpNorm_congr_ae hfill, eLpNorm_congr_ae hae]
  exact eLpNorm_exteriorFill_obstacle_le hne hE hU hV hη hbounds hone hzero hθ hdens
    hobs hp hmeas (hu.ae_eq hae)

end IsotropicDrift.Foundations.Extension
