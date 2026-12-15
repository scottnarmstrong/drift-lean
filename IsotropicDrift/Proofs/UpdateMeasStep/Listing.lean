/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMeasStep.RandomFinsum
public import IsotropicDrift.Proofs.UpdateMeasStep.Cover
public import IsotropicDrift.Foundations.MeasFields.RandomSums

/-!
# Random countable sets given by a measurable listing

A random set `A ω ⊆ α` (labels, holes) is *listed* by countably many maps `ℓ j : Ω → α` with
measurable membership events `j ∈ S ω`, injectively on `S ω`, with image `A ω`
(`Proofs/UpdateMeasurable` `exists_labels_listing`, `exists_measurable_config_listing`; the
listings of the holes, the root and the annular index sets are inputs).
Sums and products over `A ω` of fields which are measurable along the listing are then measurable
random fields: `∑ᶠ i ∈ A ω, F i ω x = ∑ᶠ j ∈ S ω, F (ℓ j ω) ω x`.

* `IsListing`, `IsListing.mono`
* `hasMeasVersion_finsum_mem_listing`, `hasMeasVersion_finprod_mem_listing`
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.UpdateMeasStep

open IsotropicDrift.Foundations.MeasFields

variable {Ω α ι : Type*} [MeasurableSpace Ω]

/-- `(ℓ, S)` is a measurable listing of the random set `A`. -/
structure IsListing (ℓ : ι → Ω → α) (S : Ω → Set ι) (A : Ω → Set α) : Prop where
  /-- The membership events are measurable. -/
  measurableSet : ∀ j, MeasurableSet {ω | j ∈ S ω}
  /-- The listing is injective on `S ω`. -/
  injOn : ∀ ω, InjOn (fun j => ℓ j ω) (S ω)
  /-- Its image is `A ω`. -/
  image_eq : ∀ ω, (fun j => ℓ j ω) '' S ω = A ω

/-- The sub-listing of the indices satisfying a measurable event lists the matching subset. -/
theorem IsListing.restrict {ℓ : ι → Ω → α} {S : Ω → Set ι} {A : Ω → Set α}
    (h : IsListing ℓ S A) (P : ι → Ω → Prop) (hP : ∀ j, MeasurableSet {ω | P j ω}) :
    IsListing ℓ (fun ω => {j | j ∈ S ω ∧ P j ω})
      (fun ω => (fun j => ℓ j ω) '' {j | j ∈ S ω ∧ P j ω}) where
  measurableSet j := (h.measurableSet j).inter (hP j)
  injOn ω := (h.injOn ω).mono fun _ hj => hj.1
  image_eq _ := rfl

/-- **Filtering a listing by a measurable condition on the listed point.** -/
theorem IsListing.filter {ℓ : ι → Ω → α} {S : Ω → Set ι} {A : Ω → Set α}
    (h : IsListing ℓ S A) (Q : Ω → α → Prop)
    (hQ : ∀ j, MeasurableSet {ω | j ∈ S ω ∧ Q ω (ℓ j ω)}) :
    IsListing ℓ (fun ω => {j | j ∈ S ω ∧ Q ω (ℓ j ω)}) (fun ω => {a ∈ A ω | Q ω a}) where
  measurableSet j := hQ j
  injOn ω := (h.injOn ω).mono fun _ hj => hj.1
  image_eq ω := by
    ext a
    constructor
    · rintro ⟨j, ⟨hj, hQj⟩, rfl⟩
      exact ⟨by rw [← h.image_eq ω]; exact ⟨j, hj, rfl⟩, hQj⟩
    · rintro ⟨ha, hQa⟩
      rw [← h.image_eq ω] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      exact ⟨j, ⟨hj, hQa⟩, rfl⟩

section

variable {β E : Type*} [MeasurableSpace β] [MeasurableSpace E] [Countable ι]
  {μ : Measure β}

/-- **Sums over a listed random set.** -/
theorem hasMeasVersion_finsum_mem_listing [AddCommMonoid E] [MeasurableAdd₂ E] [MeasurableSingletonClass E]
    {ℓ : ι → Ω → α} {S : Ω → Set ι} {A : Ω → Set α} (hl : IsListing ℓ S A) {F : α → Ω → β → E}
    (hF : ∀ j, HasMeasVersion μ (fun ω : {ω | j ∈ S ω} => fun x => F (ℓ j ω) ω x)) :
    HasMeasVersion μ (fun ω x => ∑ᶠ i ∈ A ω, F i ω x) := by
  classical
  have h : HasMeasVersion μ (fun ω x => ∑ᶠ j, if j ∈ S ω then F (ℓ j ω) ω x else 0) :=
    hasMeasVersion_finsum_countable fun j =>
      hasMeasVersion_ite_event 0 (E := {ω | j ∈ S ω}) (hl.measurableSet j) (hF j)
  refine h.congr fun ω => Filter.Eventually.of_forall fun x => ?_
  show _ = ∑ᶠ i ∈ A ω, F i ω x
  have e1 : ∑ᶠ i ∈ A ω, F i ω x = ∑ᶠ j ∈ S ω, F (ℓ j ω) ω x := by
    rw [← hl.image_eq ω]
    exact finsum_mem_image (hl.injOn ω)
  rw [e1, finsum_mem_def]
  refine finsum_congr fun j => ?_
  by_cases hj : j ∈ S ω <;> simp [hj]

/-- **Products over a listed random set.** -/
theorem hasMeasVersion_finprod_mem_listing {ℓ : ι → Ω → α} {S : Ω → Set ι} {A : Ω → Set α}
    (hl : IsListing ℓ S A) {F : α → Ω → β → ℝ}
    (hF : ∀ j, HasMeasVersion μ (fun ω : {ω | j ∈ S ω} => fun x => F (ℓ j ω) ω x)) :
    HasMeasVersion μ (fun ω x => ∏ᶠ i ∈ A ω, F i ω x) := by
  classical
  have h : HasMeasVersion μ (fun ω x => ∏ᶠ j, if j ∈ S ω then F (ℓ j ω) ω x else 1) :=
    hasMeasVersion_finprod_countable fun j =>
      hasMeasVersion_ite_event 1 (E := {ω | j ∈ S ω}) (hl.measurableSet j) (hF j)
  refine h.congr fun ω => Filter.Eventually.of_forall fun x => ?_
  show _ = ∏ᶠ i ∈ A ω, F i ω x
  have e1 : ∏ᶠ i ∈ A ω, F i ω x = ∏ᶠ j ∈ S ω, F (ℓ j ω) ω x := by
    rw [← hl.image_eq ω]
    exact finprod_mem_image (hl.injOn ω)
  rw [e1, finprod_mem_def]
  refine finprod_congr fun j => ?_
  by_cases hj : j ∈ S ω <;> simp [hj]

end

end IsotropicDrift.Proofs.UpdateMeasStep

end
