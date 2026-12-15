/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Finite sums and products over a countable index type, without a finiteness hypothesis

For a countable family `G i` of measurable functions, the `finsum` `p ↦ ∑ᶠ i, G i p` (which is `0`
when the support is infinite) is measurable: the event that the support is finite is a countable
union of countable intersections, and on the event that the support is exactly the finset `s` the
function is the finite sum over `s`.  The same holds for `finprod`.  Lifted to random fields with
measurable versions, no local finiteness of the family has to be known to conclude measurability.

* `measurable_finprod_countable`, `measurable_finsum_countable`
* `hasMeasVersion_finprod_countable`, `hasMeasVersion_finsum_countable`
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Proofs.UpdateMeasStep

open IsotropicDrift.Foundations.MeasFields

variable {X E ι : Type*} [MeasurableSpace X] [MeasurableSpace E] [Countable ι]

/-- The event that the multiplicative support of a countable measurable family is exactly `s`. -/
@[to_additive]
private theorem measurableSet_mulSupport_eq [One E] [MeasurableSingletonClass E]
    {G : ι → X → E} (hG : ∀ i, Measurable (G i)) (s : Finset ι) :
    MeasurableSet {p | Function.mulSupport (fun i => G i p) = ↑s} := by
  have : {p | Function.mulSupport (fun i => G i p) = ↑s} =
      ⋂ i, ({p | i ∈ s} ∩ {p | G i p ≠ 1}) ∪ ({p | i ∉ s} ∩ {p | G i p = 1}) := by
    ext p
    simp only [mem_ofPred_eq, Set.ext_iff, Function.mem_mulSupport, Finset.mem_coe, mem_iInter,
      mem_union, mem_inter_iff]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ s <;> simp [hi]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.union ?_ ?_
  · exact (MeasurableSet.const _).inter ((hG i) (measurableSet_singleton 1).compl)
  · exact (MeasurableSet.const _).inter ((hG i) (measurableSet_singleton 1))

/-- **Measurability of `∏ᶠ` over a countable index type.** -/
@[to_additive /-- **Measurability of `∑ᶠ` over a countable index type.** -/]
theorem measurable_finprod_countable [CommMonoid E] [MeasurableMul₂ E] [MeasurableSingletonClass E]
    {G : ι → X → E} (hG : ∀ i, Measurable (G i)) :
    Measurable fun p => ∏ᶠ i, G i p := by
  classical
  intro U hU
  have hfin : {p | (Function.mulSupport fun i => G i p).Finite} =
      ⋃ s : Finset ι, {p | Function.mulSupport (fun i => G i p) = ↑s} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      exact ⟨h.toFinset, by simp⟩
    · rintro ⟨s, hs⟩
      rw [hs]
      exact s.finite_toSet
  have hpre : (fun p => ∏ᶠ i, G i p) ⁻¹' U =
      (⋃ s : Finset ι, {p | Function.mulSupport (fun i => G i p) = ↑s} ∩
        {p | ∏ i ∈ s, G i p ∈ U}) ∪
      ({p | ¬ (Function.mulSupport fun i => G i p).Finite} ∩ {_p | (1 : E) ∈ U}) := by
    ext p
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    by_cases h : (Function.mulSupport fun i => G i p).Finite
    · constructor
      · intro hp
        left
        refine ⟨h.toFinset, by simp, ?_⟩
        rw [← finprod_eq_prod_of_mulSupport_toFinset_subset _ h (subset_refl _)]
        exact hp
      · rintro (⟨s, hs, hp⟩ | ⟨hn, _⟩)
        · rwa [finprod_eq_prod_of_mulSupport_subset _ (s := s) (by rw [hs])]
        · exact absurd h hn
    · rw [finprod_of_infinite_mulSupport h]
      constructor
      · intro hp
        exact Or.inr ⟨h, hp⟩
      · rintro (⟨s, hs, _⟩ | ⟨_, hp⟩)
        · exact absurd (by rw [hs]; exact s.finite_toSet) h
        · exact hp
  rw [hpre]
  refine MeasurableSet.union (MeasurableSet.iUnion fun s => ?_) ?_
  · exact (measurableSet_mulSupport_eq hG s).inter
      ((Finset.measurable_prod s fun i _ => hG i) hU)
  · refine MeasurableSet.inter ?_ (MeasurableSet.const _)
    have : {p | ¬ (Function.mulSupport fun i => G i p).Finite} =
        (⋃ s : Finset ι, {p | Function.mulSupport (fun i => G i p) = ↑s})ᶜ := by
      rw [← hfin]
      rfl
    rw [this]
    exact (MeasurableSet.iUnion fun s => measurableSet_mulSupport_eq hG s).compl

section

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure α}

/-- **Countable products of fields with measurable versions** (no finiteness assumption). -/
@[to_additive /-- **Countable sums of fields with measurable versions** (no finiteness assumption). -/]
theorem hasMeasVersion_finprod_countable [CommMonoid E] [MeasurableMul₂ E] [MeasurableSingletonClass E]
    {F : ι → Ω → α → E} (hF : ∀ i, HasMeasVersion μ (F i)) :
    HasMeasVersion μ (fun ω x => ∏ᶠ i, F i ω x) := by
  choose G hG hGF using hF
  refine ⟨fun p => ∏ᶠ i, G i p, measurable_finprod_countable hG, fun ω => ?_⟩
  filter_upwards [ae_all_iff.2 fun i => hGF i ω] with x hx
  exact finprod_congr hx

end

end IsotropicDrift.Proofs.UpdateMeasStep

end
