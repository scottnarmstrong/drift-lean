/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.RestrictedVolume
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Measure and norm estimates for a smooth pullback

Sphere inversion at the walls of a round shell exchanges two bounded
collars. For the round Neumann estimate in Section 4 of an earlier version,
the derivative determinant of the inverse bounds the pullback on Lᵖ.
-/

public section

open MeasureTheory PDE Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {U V : Set (Vec d)} {φ ψ : Vec d → Vec d}

/-- If a chart has a smooth inverse, the absolute Jacobian bound for that
inverse gives a bound on the pushforward of the source volume. -/
theorem map_volumeOn_le_of_inverse_jacobian
    (hV : MeasurableSet V) (hφ : Measurable φ) (hψ : Measurable ψ)
    (hmap : Set.image ψ V = U) (hinv : ∀ y ∈ V, φ (ψ y) = y)
    (D : Vec d → Vec d →L[ℝ] Vec d)
    (hD : ∀ y ∈ V, HasFDerivWithinAt ψ (D y) V y)
    {J : ℝ≥0∞} (hJ : ∀ y ∈ V, ENNReal.ofReal |(D y).det| ≤ J) :
    Measure.map φ (volumeOn U) ≤ J • volumeOn V := by
  let j := fun y => ENNReal.ofReal |(D y).det|
  let ν := (volumeOn V).withDensity j
  have hinj : InjOn ψ V := fun y hy z hz h =>
    (hinv y hy).symm.trans ((congrArg φ h).trans (hinv z hz))
  have hmap' : Measure.map ψ ν = volumeOn U := by
    rw [← hmap]
    exact map_withDensity_abs_det_fderiv_eq_addHaar volume hV.nullMeasurableSet hD hinj
  have hInv : φ ∘ ψ =ᵐ[ν] id := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem hV).mono fun y hy => hinv y hy
  have heq : Measure.map φ (volumeOn U) = ν := by
    rw [← hmap', Measure.map_map hφ hψ, Measure.map_congr hInv, Measure.map_id]
  rw [heq, ← withDensity_const]
  exact withDensity_mono ((ae_restrict_mem hV).mono fun y hy => hJ y hy)

/-- A finite measure-domination bound transports both membership and norm
control for scalar and vector Lebesgue functions. -/
theorem memLp_comp_and_eLpNorm_le_of_map_volumeOn_le
    {E : Type*} [NormedAddCommGroup E] {p J : ℝ≥0∞} (hJ : J ≠ ∞)
    (hφ : Measurable φ) (hmap : Measure.map φ (volumeOn U) ≤ J • volumeOn V)
    {f : Vec d → E} (hf : MemLp f p (volumeOn V)) :
    MemLp (f ∘ φ) p (volumeOn U) ∧
      eLpNorm (f ∘ φ) p (volumeOn U) ≤ J ^ (1 / p.toReal) * eLpNorm f p (volumeOn V) := by
  have hf' := (hf.smul_measure hJ).mono_measure hmap
  have hf'' := (memLp_map_measure_iff hf'.aestronglyMeasurable hφ.aemeasurable).mp hf'
  refine ⟨hf'', ?_⟩
  rw [← eLpNorm_map_measure hf'.aestronglyMeasurable hφ.aemeasurable]
  refine (eLpNorm_mono_measure f hmap).trans ?_
  simpa only [one_div, ENNReal.toReal_inv, smul_eq_mul] using
    eLpNorm_smul_measure_le J f p (volumeOn V)

end IsotropicDrift.Foundations.Neumann
