/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.RandomSums
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Measurable finite sums and products over a random index set

For a countable index type `ι`, a parameter space `Θ` and sets `S θ ⊆ ι` which are finite and have
measurable membership events, the sum and the product over `i ∈ S θ` of measurable functions
`f i : Θ → ℝ` are measurable functions of `θ`.  (The corresponding statements for fields with
measurable versions are `HasMeasVersion.finsum_mem_random`, `finprod_mem_random`.)  These are the
finite sums over the listed holes `D' ∈ I` of the formula `e.patch` (Section 11).
-/

public section

open MeasureTheory Filter Set
open IsotropicDrift.Foundations.MeasFields

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {Θ ι : Type*} [MeasurableSpace Θ] [Countable ι]

/-- A genuinely measurable function of a field with a measurable version, evaluated at a point
of the one-point space. -/
private theorem measurable_of_hasMeasVersion_unit {g : Θ → ℝ}
    (h : HasMeasVersion (Measure.dirac ()) (fun θ (_ : Unit) => g θ)) : Measurable g := by
  obtain ⟨G, hG, hGF⟩ := h
  have : g = fun θ => G (θ, ()) := by
    funext θ
    exact ((ae_dirac_iff (MeasurableSet.of_discrete)).mp (hGF θ)).symm
  rw [this]
  exact hG.comp (measurable_id.prodMk measurable_const)

/-- Finite sums over a random index set of measurable functions are measurable. -/
theorem measurable_finsum_mem_random {S : Θ → Set ι} (hS : ∀ i, MeasurableSet {θ | i ∈ S θ})
    (hfin : ∀ θ, (S θ).Finite) {f : ι → Θ → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable fun θ => ∑ᶠ i ∈ S θ, f i θ := by
  refine measurable_of_hasMeasVersion_unit ?_
  exact HasMeasVersion.finsum_mem_random (μ := Measure.dirac ()) hS hfin
    (F := fun i θ (_ : Unit) => f i θ) fun i => HasMeasVersion.of_measurable
      ((hf i).comp measurable_fst)

/-- Finite products over a random index set of measurable functions are measurable. -/
theorem measurable_finprod_mem_random {S : Θ → Set ι} (hS : ∀ i, MeasurableSet {θ | i ∈ S θ})
    (hfin : ∀ θ, (S θ).Finite) {f : ι → Θ → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable fun θ => ∏ᶠ i ∈ S θ, f i θ := by
  refine measurable_of_hasMeasVersion_unit ?_
  exact HasMeasVersion.finprod_mem_random (μ := Measure.dirac ()) hS hfin
    (F := fun i θ (_ : Unit) => f i θ) fun i => HasMeasVersion.of_measurable
      ((hf i).comp measurable_fst)

end IsotropicDrift.Proofs.UpdateMeasPatch

end
