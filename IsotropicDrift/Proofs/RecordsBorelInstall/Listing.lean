/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Proofs.RecordsBorelInstall.StateParts
import IsotropicDrift.Proofs.UpdateMeasurable.LabelsConfig

/-!
# Random configurations from listings, and disjoint unions of configurations (Section 13 (v))

A random countable index set is given by a listing `ℓ : I → Ω → Z` with measurable membership
events `{ω | i ∈ S ω}` (Proofs/UpdateMeasurable, `exists_measurable_config_listing`).  Here the
converse is proved: a measurable injective listing of a configuration makes it a measurable random
configuration for `configSigma Z`; and the union of two measurable configurations on disjoint
supports is one.

* `measurable_encard_of_mem_measurable`: the size of a random subset of a countable set with
  measurable membership events is measurable.
* `measurable_config_of_listing`.
* `measurable_config_union_of_disjoint`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

section Encard

variable {Ω I : Type*} [MeasurableSpace Ω] [Countable I]

/-- The size of a random subset of a countable set, with measurable membership events, is
measurable. -/
theorem measurable_encard_of_mem_measurable {T : Ω → Set I}
    (hT : ∀ i, MeasurableSet {ω | i ∈ T ω}) : Measurable fun ω => (T ω).encard := by
  classical
  have hset : ∀ s : Finset I, MeasurableSet {ω | T ω = (s : Set I)} := by
    intro s
    have : {ω | T ω = (s : Set I)} = ⋂ i, {ω | i ∈ T ω ↔ i ∈ s} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, Set.ext_iff, Finset.mem_coe]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : i ∈ s
    · simp only [hi, iff_true]
      exact hT i
    · simp only [hi, iff_false]
      exact (hT i).compl
  refine measurable_to_countable' fun k => ?_
  induction k using ENat.recTopCoe with
  | coe m =>
    have : (fun ω => (T ω).encard) ⁻¹' {(m : ℕ∞)} =
        ⋃ s : {s : Finset I // s.card = m}, {ω | T ω = ((s.1 : Finset I) : Set I)} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq]
      constructor
      · intro h
        have hfin : (T ω).Finite := Set.finite_of_encard_eq_coe h
        refine ⟨⟨hfin.toFinset, ?_⟩, by simp⟩
        have := h
        rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
      · rintro ⟨s, hs⟩
        rw [hs, Set.encard_coe_eq_coe_finsetCard, s.2]
    rw [this]
    exact MeasurableSet.iUnion fun s => hset s.1
  | top =>
    have : (fun ω => (T ω).encard) ⁻¹' {⊤} = ⋂ m : ℕ, ((fun ω => (T ω).encard) ⁻¹' {(m : ℕ∞)})ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_compl_iff]
      constructor
      · intro h m hm
        rw [h] at hm
        exact ENat.top_ne_natCast m hm
      · intro h
        by_contra hne
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
        exact h m hm.symm
    rw [this]
    refine MeasurableSet.iInter fun m => ?_
    refine MeasurableSet.compl ?_
    have : (fun ω => (T ω).encard) ⁻¹' {(m : ℕ∞)} =
        ⋃ s : {s : Finset I // s.card = m}, {ω | T ω = ((s.1 : Finset I) : Set I)} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq]
      constructor
      · intro h
        have hfin : (T ω).Finite := Set.finite_of_encard_eq_coe h
        refine ⟨⟨hfin.toFinset, ?_⟩, by simp⟩
        have := h
        rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
      · rintro ⟨s, hs⟩
        rw [hs, Set.encard_coe_eq_coe_finsetCard, s.2]
    rw [this]
    exact MeasurableSet.iUnion fun s => hset s.1


/-- **A measurable injective listing makes a configuration measurable.** -/
theorem measurable_config_of_listing {Z : Type*} [MeasurableSpace Z] {ℓ : I → Ω → Z}
    {S : Ω → Set I} {F : Ω → Set Z} (hℓ : ∀ i, Measurable (ℓ i))
    (hS : ∀ i, MeasurableSet {ω | i ∈ S ω}) (hinj : ∀ ω, InjOn (fun i => ℓ i ω) (S ω))
    (himg : ∀ ω, (fun i => ℓ i ω) '' S ω = F ω) :
    @Measurable Ω (Set Z) _ (configSigma Z) F := by
  refine IsotropicDrift.Proofs.UpdateMeasurable.measurable_config_of_count fun E hE => ?_
  have h1 : ∀ ω, (F ω ∩ E).encard = {i | i ∈ S ω ∧ ℓ i ω ∈ E}.encard := by
    intro ω
    have himg' : F ω ∩ E = (fun i => ℓ i ω) '' {i | i ∈ S ω ∧ ℓ i ω ∈ E} := by
      rw [← himg ω]
      ext z
      simp only [mem_inter_iff, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hz⟩
        exact ⟨i, ⟨hi, hz⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hz⟩, rfl⟩
        exact ⟨⟨i, hi, rfl⟩, hz⟩
    rw [himg']
    exact (hinj ω).mono (fun i hi => hi.1) |>.encard_image
  have : (fun ω => (F ω ∩ E).encard) = fun ω => {i | i ∈ S ω ∧ ℓ i ω ∈ E}.encard :=
    funext h1
  rw [this]
  refine measurable_encard_of_mem_measurable fun i => ?_
  exact (hS i).inter ((hℓ i) hE)

end Encard


/-- The union of two measurable configurations with disjoint values is measurable. -/
theorem measurable_config_union_of_disjoint {Z α : Type*} [MeasurableSpace Z] {M : MeasurableSpace α}
    {F G : α → Set Z} (hF : Measurable[M, configSigma Z] F) (hG : Measurable[M, configSigma Z] G)
    (hd : ∀ a, Disjoint (F a) (G a)) : Measurable[M, configSigma Z] fun a => F a ∪ G a := by
  refine @IsotropicDrift.Proofs.UpdateMeasurable.measurable_config_of_count α Z M _
    (fun a => F a ∪ G a) fun E hE => ?_
  have h : (fun a => (F a ∪ G a) ∩ E) = fun a => (F a ∩ E) ∪ (G a ∩ E) := by
    funext a
    rw [Set.union_inter_distrib_right]
  have h2 : (fun a => ((F a ∪ G a) ∩ E).encard) = fun a => (F a ∩ E).encard + (G a ∩ E).encard := by
    funext a
    rw [Set.union_inter_distrib_right,
      Set.encard_union_eq ((hd a).mono Set.inter_subset_left Set.inter_subset_left)]
  rw [h2]
  exact (measurable_encard_of_configSigma hF hE).add (measurable_encard_of_configSigma hG hE)

end IsotropicDrift.Construction

end
