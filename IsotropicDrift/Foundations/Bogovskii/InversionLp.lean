/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.InversionCollar
public import PDEFoundation.Measure.RestrictedVolume
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Lebesgue estimates for collar reflection

The norm of pullback is bounded by the collar Jacobian,
in any finite exponent used for the Neumann problem.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Spherical inversion is measurable, including with its value at zero. -/
theorem measurable_sphereInversion {d : ℕ} : Measurable (sphereInversion (d := d)) := by
  have hq : Continuous (vecNormSq (d := d)) := by
    unfold vecNormSq vecDot
    fun_prop
  exact hq.measurable.inv.smul measurable_id

/-- The reflected outer volume is dominated by a multiple of the
inner-collar volume. -/
theorem map_sphereInversion_outer_le {d : ℕ} {b : ℝ} (hb : 1 < b) :
    Measure.map (sphereInversion (d := d)) (volumeOn (outerSphereCollar b)) ≤
      ENNReal.ofReal (b ^ d) • volumeOn (innerSphereCollar b) := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.map_apply measurable_sphereInversion hS, Measure.smul_apply, smul_eq_mul]
  have hm : Measurable (S.indicator (fun _ : Vec d => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS
  have h := lintegral_comp_sphereInversion_outer_le hb _ hm.aemeasurable
  have he : (fun x => S.indicator (fun _ => (1 : ℝ≥0∞)) (sphereInversion x)) =
      (sphereInversion ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) := rfl
  have he₁ : (∫⁻ x, (sphereInversion ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) x
      ∂volumeOn (outerSphereCollar b)) = (volumeOn (outerSphereCollar b)) (sphereInversion ⁻¹' S) :=
    lintegral_indicator_one (measurable_sphereInversion hS)
  have he₂ : (∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x ∂volumeOn (innerSphereCollar b)) =
      (volumeOn (innerSphereCollar b)) S := lintegral_indicator_one hS
  rw [he, he₁, he₂] at h
  exact h

/-- An inner-collar (L^p) function remains in (L^p) after reflection. -/
theorem memLp_comp_sphereInversion_outer {d : ℕ} {b : ℝ} (hb : 1 < b)
    {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f : Vec d → E}
    (hf : MemLp f p (volumeOn (innerSphereCollar b))) :
    MemLp (fun x => f (sphereInversion x)) p (volumeOn (outerSphereCollar b)) :=
  (hf.of_measure_le_smul ENNReal.ofReal_ne_top (map_sphereInversion_outer_le hb)).comp_of_map
    measurable_sphereInversion.aemeasurable

/-- The quantitative (L^p) bound for reflection from the inner collar. -/
theorem eLpNorm_comp_sphereInversion_outer_le {d : ℕ} {b : ℝ} (hb : 1 < b)
    {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f : Vec d → E}
    (hf : AEStronglyMeasurable f (volumeOn (innerSphereCollar b))) :
    eLpNorm (fun x => f (sphereInversion x)) p (volumeOn (outerSphereCollar b)) ≤
      ENNReal.ofReal (b ^ d) ^ (1 / p).toReal * eLpNorm f p (volumeOn (innerSphereCollar b)) := by
  have hμ := map_sphereInversion_outer_le (d := d) hb
  have hg := hf.mono_ac (Measure.absolutelyContinuous_of_le_smul hμ)
  change eLpNorm (f ∘ sphereInversion) p (volumeOn (outerSphereCollar b)) ≤ _
  rw [← eLpNorm_map_measure hg measurable_sphereInversion.aemeasurable]
  exact eLpNorm_le_of_measure_le_smul hμ

end IsotropicDrift.Foundations.Bogovskii
