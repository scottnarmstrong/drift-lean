/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Finprod
import IsotropicDrift.Proofs.UpdateMeasurable.ConfigEnumeration
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENat

/-!
# Random countable sets with a measurable listing (Section 11)

The random geometry of `d.update` (labels, retained balls, root balls, holes, index sets) consists
of random countable sets of marks.  `HasMeasListing F` says that `F ω` is listed, without
repetition, by countably many measurable maps `ℓ i`, `i ∈ S ω`, with measurable membership events.
The class is closed under measurable images (also depending on the parameter), measurable
selections, countable unions and changes of the parameter; quantifiers, sums and products over a
listed set are measurable; and it contains every `configSigma`-measurable configuration with
finite traces on a countable family of pieces.
-/

public section

open Set Function MeasureTheory
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.UpdateMeasGeometry

variable {Ω Ω' X Z W M : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  [MeasurableSpace Z] [MeasurableSpace W]

/-- A random countable set of marks, listed measurably and without repetition. -/
@[expose] def HasMeasListing (F : Ω → Set Z) : Prop :=
  ∃ (ℓ : ℕ → Ω → Z) (S : Ω → Set ℕ), (∀ i, Measurable (ℓ i)) ∧
    (∀ i, MeasurableSet {ω | i ∈ S ω}) ∧ (∀ ω, InjOn (fun i => ℓ i ω) (S ω)) ∧
    ∀ ω, (fun i => ℓ i ω) '' S ω = F ω

namespace HasMeasListing

variable {F G : Ω → Set Z}

/-- A listing by any countable index type, possibly with repetitions, gives a listing. -/
theorem of_countable {ι : Type*} [Countable ι] [Nonempty Z] [MeasurableEq Z] (ℓ : ι → Ω → Z)
    (S : Ω → Set ι) (hℓ : ∀ i, Measurable (ℓ i)) (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (himg : ∀ ω, (fun i => ℓ i ω) '' S ω = F ω) : HasMeasListing F := by
  classical
  obtain ⟨z0⟩ := ‹Nonempty Z›
  obtain ⟨e, he⟩ : ∃ e : ℕ → Option ι, Surjective e := exists_surjective_nat _
  let ℓ' : Option ι → Ω → Z := fun o => Option.elim o (fun _ => z0) ℓ
  have hℓ' : ∀ o, Measurable (ℓ' o) := by
    intro o
    cases o with
    | none => exact measurable_const
    | some i => exact hℓ i
  let A : ℕ → Set Ω := fun n => {ω | ∃ i ∈ S ω, e n = some i}
  have hA : ∀ n, MeasurableSet (A n) := by
    intro n
    have : A n = ⋃ i, ⋃ (_ : e n = some i), {ω | i ∈ S ω} := by
      ext ω
      simp only [A, mem_ofPred_eq, mem_iUnion, exists_prop, and_comm]
    rw [this]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hS i
  let T : Ω → Set ℕ := fun ω => {n | ω ∈ A n ∧ ∀ m < n, ω ∈ A m → ℓ' (e m) ω ≠ ℓ' (e n) ω}
  refine ⟨fun n => ℓ' (e n), T, fun n => hℓ' (e n), fun n => ?_, fun ω => ?_, fun ω => ?_⟩
  · have : {ω | n ∈ T ω} =
        A n ∩ ⋂ m, ⋂ (_ : m < n), (A m)ᶜ ∪ {ω | ℓ' (e m) ω = ℓ' (e n) ω}ᶜ := by
      ext ω
      simp only [T, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
        imp_iff_not_or, ne_eq]
    rw [this]
    exact (hA n).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      (hA m).compl.union (measurableSet_eq_fun (hℓ' (e m)) (hℓ' (e n))).compl)
  · intro n hn m hm heq
    rcases lt_trichotomy n m with h | h | h
    · exact absurd heq (hm.2 n h hn.1)
    · exact h
    · exact absurd heq.symm (hn.2 m h hm.1)
  · rw [← himg ω]
    ext z
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨i, hi, hei⟩ := hn.1
      refine ⟨i, hi, ?_⟩
      change ℓ i ω = ℓ' (e n) ω
      rw [hei]
      rfl
    · rintro ⟨i, hi, rfl⟩
      have hex : ∃ n, ω ∈ A n ∧ ℓ' (e n) ω = ℓ i ω := by
        obtain ⟨n, hn⟩ := he (some i)
        exact ⟨n, ⟨i, hi, hn⟩, by rw [hn]; rfl⟩
      refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, fun m hm hAm h => ?_⟩, (Nat.find_spec hex).2⟩
      exact Nat.find_min hex hm ⟨hAm, h.trans (Nat.find_spec hex).2⟩

/-- Change of the parameter. -/
theorem comp (hF : HasMeasListing F) {φ : Ω' → Ω} (hφ : Measurable φ) :
    HasMeasListing (fun ω => F (φ ω)) := by
  obtain ⟨ℓ, S, hℓ, hS, hinj, himg⟩ := hF
  exact ⟨fun i ω => ℓ i (φ ω), fun ω => S (φ ω), fun i => (hℓ i).comp hφ,
    fun i => hφ (hS i), fun ω => hinj (φ ω), fun ω => himg (φ ω)⟩

/-- A listed set is countable. -/
theorem countable (hF : HasMeasListing F) (ω : Ω) : (F ω).Countable := by
  obtain ⟨ℓ, S, -, -, -, himg⟩ := hF
  rw [← himg ω]
  exact (to_countable (S ω)).image _

/-- The image under a map depending measurably on the parameter. -/
theorem image_random [Nonempty W] [MeasurableEq W] (hF : HasMeasListing F) {g : Ω × Z → W}
    (hg : Measurable g) : HasMeasListing (fun ω => (fun z => g (ω, z)) '' F ω) := by
  obtain ⟨ℓ, S, hℓ, hS, -, himg⟩ := hF
  refine of_countable (fun i ω => g (ω, ℓ i ω)) S
    (fun i => hg.comp (measurable_id.prodMk (hℓ i))) hS fun ω => ?_
  rw [← himg ω, image_image]

/-- The image under a measurable map. -/
theorem image [Nonempty W] [MeasurableEq W] (hF : HasMeasListing F) {g : Z → W}
    (hg : Measurable g) : HasMeasListing (fun ω => g '' F ω) :=
  hF.image_random (g := fun q => g q.2) (hg.comp measurable_snd)

/-- The members of a listed set satisfying a measurable condition. -/
theorem filter (hF : HasMeasListing F) {P : Ω → Z → Prop}
    (hP : MeasurableSet {r : Ω × Z | P r.1 r.2}) : HasMeasListing (fun ω => {z ∈ F ω | P ω z}) := by
  obtain ⟨ℓ, S, hℓ, hS, hinj, himg⟩ := hF
  refine ⟨ℓ, fun ω => {i ∈ S ω | P ω (ℓ i ω)}, hℓ, fun i => ?_,
    fun ω => (hinj ω).mono fun _ h => h.1, fun ω => ?_⟩
  · exact (hS i).inter ((measurable_id.prodMk (hℓ i)) hP)
  · ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨himg ω ▸ mem_image_of_mem _ hi.1, hi.2⟩
    · rintro ⟨hz, hPz⟩
      rw [← himg ω] at hz
      obtain ⟨i, hi, rfl⟩ := hz
      exact ⟨i, ⟨hi, hPz⟩, rfl⟩

/-- A countable union of listed sets. -/
theorem iUnion {κ : Type*} [Countable κ] [Nonempty Z] [MeasurableEq Z] {F : κ → Ω → Set Z}
    (hF : ∀ k, HasMeasListing (F k)) : HasMeasListing (fun ω => ⋃ k, F k ω) := by
  choose ℓ S hℓ hS _ himg using hF
  refine of_countable (ι := κ × ℕ) (fun p ω => ℓ p.1 p.2 ω) (fun ω => {p | p.2 ∈ S p.1 ω})
    (fun p => hℓ p.1 p.2) (fun p => hS p.1 p.2) fun ω => ?_
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨p.1, himg p.1 ω ▸ mem_image_of_mem _ hp⟩
  · intro hz
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    rw [← himg k ω] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    exact ⟨(k, i), hi, rfl⟩

/-- An existential quantifier over a listed set. -/
theorem measurableSet_exists (hF : HasMeasListing F) {φ : X → Ω} (hφ : Measurable φ)
    {P : X → Z → Prop} (hP : MeasurableSet {r : X × Z | P r.1 r.2}) :
    MeasurableSet {x | ∃ z ∈ F (φ x), P x z} := by
  obtain ⟨ℓ, S, hℓ, hS, -, himg⟩ := hF
  have : {x | ∃ z ∈ F (φ x), P x z} = ⋃ i, φ ⁻¹' {ω | i ∈ S ω} ∩ {x | P x (ℓ i (φ x))} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, ← himg (φ x),
      exists_mem_image]
  rw [this]
  exact MeasurableSet.iUnion fun i =>
    (hφ (hS i)).inter ((measurable_id.prodMk ((hℓ i).comp hφ)) hP)

/-- A universal quantifier over a listed set. -/
theorem measurableSet_forall (hF : HasMeasListing F) {φ : X → Ω} (hφ : Measurable φ)
    {P : X → Z → Prop} (hP : MeasurableSet {r : X × Z | P r.1 r.2}) :
    MeasurableSet {x | ∀ z ∈ F (φ x), P x z} := by
  have h := (hF.measurableSet_exists hφ (P := fun x z => ¬ P x z) hP.compl).compl
  have : {x | ∀ z ∈ F (φ x), P x z} = {x | ∃ z ∈ F (φ x), ¬ P x z}ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, not_not]
  rwa [this]

/-- The graph of a listed set. -/
theorem measurableSet_graph [MeasurableEq Z] (hF : HasMeasListing F) :
    MeasurableSet {q : Ω × Z | q.2 ∈ F q.1} := by
  have h := hF.measurableSet_exists (X := Ω × Z) measurable_fst (P := fun q z => z = q.2)
    (measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst))
  simpa only [exists_eq_right] using h

/-- A product over a listed set of a jointly measurable factor. -/
@[to_additive
  /-- A sum over a listed set of a jointly measurable summand. -/]
theorem measurable_finprod [CommMonoid M] [MeasurableSpace M] [MeasurableMul₂ M]
    [MeasurableSingletonClass M] (hF : HasMeasListing F) {φ : X → Ω} (hφ : Measurable φ)
    {g : X → Z → M} (hg : Measurable fun r : X × Z => g r.1 r.2) :
    Measurable fun x => ∏ᶠ z ∈ F (φ x), g x z := by
  classical
  obtain ⟨ℓ, S, hℓ, hS, hinj, himg⟩ := hF
  have heq : (fun x => ∏ᶠ z ∈ F (φ x), g x z) =
      fun x => ∏ᶠ i, if i ∈ S (φ x) then g x (ℓ i (φ x)) else 1 := by
    funext x
    rw [← himg (φ x), finprod_mem_image (hinj (φ x)), finprod_mem_def]
    exact finprod_congr fun i => by rw [mulIndicator_apply]
  rw [heq]
  refine measurable_finprod_countable _ fun i => ?_
  exact Measurable.ite (hφ (hS i)) (hg.comp (measurable_id.prodMk ((hℓ i).comp hφ)))
    measurable_const

/-- A listed set is a measurable random configuration. -/
theorem measurable_configSigma (hF : HasMeasListing F) :
    @Measurable Ω (Set Z) _ (configSigma Z) F := by
  classical
  obtain ⟨ℓ, S, hℓ, hS, hinj, himg⟩ := hF
  refine UpdateMeasurable.measurable_config_of_count fun E hE => ?_
  let T : Ω → Set ℕ := fun ω => {i ∈ S ω | ℓ i ω ∈ E}
  have hT : ∀ i, MeasurableSet {ω | i ∈ T ω} := fun i => (hS i).inter (hℓ i hE)
  have heq : (fun ω => (F ω ∩ E).encard) =
      fun ω => ⨆ N, (((Finset.range N).filter fun i => i ∈ T ω).card : ℕ∞) := by
    funext ω
    have h1 : F ω ∩ E = (fun i => ℓ i ω) '' T ω := by
      rw [← himg ω]
      ext z
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hz⟩
        exact ⟨i, ⟨hi, hz⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi.1, rfl⟩, hi.2⟩
    rw [h1, ((hinj ω).mono fun _ h => h.1).encard_image]
    have h2 : T ω = ⋃ N, ((Finset.range N).filter fun i => i ∈ T ω : Set ℕ) := by
      ext i
      simp only [mem_iUnion, Finset.coe_filter, Finset.mem_range, mem_ofPred_eq]
      exact ⟨fun hi => ⟨i + 1, Nat.lt_succ_self i, hi⟩, fun ⟨_, _, hi⟩ => hi⟩
    conv_lhs => rw [h2]
    rw [UpdateMeasurable.encard_iUnion_of_monotone]
    · exact iSup_congr fun N => encard_coe_eq_coe_finsetCard _
    · intro N N' hN i hi
      simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hi ⊢
      exact ⟨lt_of_lt_of_le hi.1 hN, hi.2⟩
  rw [heq]
  let _ : BorelSpace ℕ∞ := ⟨by
    change (⊤ : MeasurableSpace ℕ∞) = borel ℕ∞
    exact borel_eq_top_of_countable.symm⟩
  refine Measurable.iSup fun N => ?_
  have hc : Measurable fun ω => ((Finset.range N).filter fun i => i ∈ T ω).card := by
    have : (fun ω => ((Finset.range N).filter fun i => i ∈ T ω).card) =
        fun ω => ∑ i ∈ Finset.range N, if i ∈ T ω then 1 else 0 := by
      funext ω
      exact Finset.card_filter _ _
    rw [this]
    exact Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite (hT i) measurable_const measurable_const
  exact (measurable_of_countable fun k : ℕ => (k : ℕ∞)).comp hc

end HasMeasListing

/-- A configuration with finite traces on the fibres of a measurable key function is listed. -/
theorem hasMeasListing_of_configSigma [Nonempty Z] [MeasurableEq Z] (e : Z → ℝ)
    (he : MeasurableEmbedding e) {F : Ω → Set Z} (hF : Measurable[_, configSigma Z] F)
    (κ : Z → ℕ) (hκ : Measurable κ) (hfin : ∀ ω k, {z ∈ F ω | κ z = k}.Finite) :
    HasMeasListing F := by
  have h := UpdateMeasurable.exists_measurable_config_listing e he hF (W := fun k => κ ⁻¹' {k})
    (fun k => hκ (measurableSet_singleton k))
    (fun k k' hne => Set.disjoint_left.2 fun z h h' => hne (h.symm.trans h'))
    (fun z => ⟨κ z, rfl⟩) (fun ω k => hfin ω k)
  obtain ⟨ℓ, S, hℓ, hS, -, himg⟩ := h
  exact HasMeasListing.of_countable ℓ S hℓ hS himg

/-- The infimum of a random set of natural numbers with measurable membership events. -/
theorem measurable_sInf_nat {A : Ω → Set ℕ} (hA : ∀ k, MeasurableSet {ω | k ∈ A ω}) :
    Measurable fun ω => sInf (A ω) := by
  classical
  refine measurable_to_countable' fun n => ?_
  have : (fun ω => sInf (A ω)) ⁻¹' {n} =
      ({ω | n ∈ A ω} ∩ ⋂ m, ⋂ (_ : m < n), {ω | m ∈ A ω}ᶜ) ∪
        ⋃ (_ : n = 0), ⋂ m, {ω | m ∈ A ω}ᶜ := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, mem_compl_iff, mem_iUnion, exists_prop]
    constructor
    · intro h
      by_cases hne : (A ω).Nonempty
      · exact Or.inl ⟨h ▸ Nat.sInf_mem hne, fun m hm => Nat.notMem_of_lt_sInf (h ▸ hm)⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        refine Or.inr ⟨by rw [← h, hne, Nat.sInf_empty], fun m => ?_⟩
        rw [hne]
        exact notMem_empty m
    · rintro (⟨hn, hlt⟩ | ⟨hn, hnone⟩)
      · refine le_antisymm (Nat.sInf_le hn) (le_of_not_gt fun h => ?_)
        exact hlt _ h (Nat.sInf_mem ⟨n, hn⟩)
      · rw [hn, show A ω = ∅ from eq_empty_of_forall_notMem hnone, Nat.sInf_empty]
  rw [this]
  exact ((hA n).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    (hA m).compl)).union (MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m => (hA m).compl)

end IsotropicDrift.Proofs.UpdateMeasGeometry

end
