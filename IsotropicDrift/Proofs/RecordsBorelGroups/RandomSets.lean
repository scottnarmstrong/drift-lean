/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Instances.ENat
import Mathlib.Logic.Encodable.Basic

/-!
# Random countable sets (Section 13, "hence Borel")

A *random countable set* is given by a listing: maps `ℓ i : Ω → Z`, `i : ℕ`, and a measurable
membership predicate `i ∈ S ω`, injective on `S ω`.  The basic facts used to show that the
random raw clusters, merges and tests of the repair are Borel: finite sums and products over a
random finite set of indices, the cardinality of a random set of indices, the removal of
repetitions from a listing and the change of the index type.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A function of a random finite set of indices is measurable if it is measurable for every
fixed value of the set. -/
theorem rbg_measurable_finset_cases {β : Type*} [MeasurableSpace β] {A : Ω → Set ℕ}
    (hA : ∀ i, Measurable fun ω => i ∈ A ω) (hfin : ∀ ω, (A ω).Finite)
    (G : Finset ℕ → Ω → β) (hG : ∀ F, Measurable (G F)) :
    Measurable fun ω => G (hfin ω).toFinset ω := by
  intro E hE
  have he : (fun ω => G (hfin ω).toFinset ω) ⁻¹' E =
      ⋃ F : Finset ℕ, {ω | ∀ i, i ∈ A ω ↔ i ∈ F} ∩ G F ⁻¹' E := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨(hfin ω).toFinset, fun i => (hfin ω).mem_toFinset.symm, h⟩
    · rintro ⟨F, hF, h⟩
      have : (hfin ω).toFinset = F := by
        ext i
        rw [(hfin ω).mem_toFinset]
        exact hF i
      rwa [this]
  rw [he]
  exact MeasurableSet.iUnion fun F =>
    (measurableSet_setOfPred.2 (Measurable.forall fun i =>
      (hA i).iff measurable_const)).inter (hG F hE)

/-- A sum over a random finite set of indices. -/
theorem rbg_measurable_finsum {M : Type*} [AddCommMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] {A : Ω → Set ℕ} (hA : ∀ i, Measurable fun ω => i ∈ A ω)
    (hfin : ∀ ω, (A ω).Finite) {f : ℕ → Ω → M} (hf : ∀ i, Measurable (f i)) :
    Measurable fun ω => ∑ᶠ i ∈ A ω, f i ω := by
  have he : (fun ω => ∑ᶠ i ∈ A ω, f i ω) = fun ω => ∑ i ∈ (hfin ω).toFinset, f i ω := by
    funext ω
    exact finsum_mem_eq_finite_toFinset_sum _ (hfin ω)
  rw [he]
  exact rbg_measurable_finset_cases hA hfin (fun F ω => ∑ i ∈ F, f i ω)
    fun F => F.measurable_fun_sum fun i _ => hf i

/-- A product over a random finite set of indices. -/
theorem rbg_measurable_finprod {M : Type*} [CommMonoid M] [MeasurableSpace M]
    [MeasurableMul₂ M] {A : Ω → Set ℕ} (hA : ∀ i, Measurable fun ω => i ∈ A ω)
    (hfin : ∀ ω, (A ω).Finite) {f : ℕ → Ω → M} (hf : ∀ i, Measurable (f i)) :
    Measurable fun ω => ∏ᶠ i ∈ A ω, f i ω := by
  have he : (fun ω => ∏ᶠ i ∈ A ω, f i ω) = fun ω => ∏ i ∈ (hfin ω).toFinset, f i ω := by
    funext ω
    exact finprod_mem_eq_finite_toFinset_prod _ (hfin ω)
  rw [he]
  exact rbg_measurable_finset_cases hA hfin (fun F ω => ∏ i ∈ F, f i ω)
    fun F => F.measurable_fun_prod fun i _ => hf i

/-- Finiteness of a random set of indices is an event. -/
theorem rbg_measurable_finite {A : Ω → Set ℕ} (hA : ∀ i, Measurable fun ω => i ∈ A ω) :
    Measurable fun ω => (A ω).Finite := by
  have he : (fun ω => (A ω).Finite) = fun ω => ∃ N : ℕ, ∀ i, i ∈ A ω → i < N := by
    funext ω
    refine propext ⟨fun h => ?_, fun ⟨N, hN⟩ => (finite_Iio N).subset hN⟩
    obtain ⟨N, hN⟩ := h.bddAbove
    exact ⟨N + 1, fun i hi => Nat.lt_succ_of_le (hN hi)⟩
  rw [he]
  exact Measurable.exists fun N => Measurable.forall fun i => (hA i).imp measurable_const

/-- An `ℕ`-valued `finsum` over any random set of indices. -/
theorem rbg_measurable_finsum_nat {A : Ω → Set ℕ} (hA : ∀ i, Measurable fun ω => i ∈ A ω)
    {f : ℕ → Ω → ℕ} (hf : ∀ i, Measurable (f i)) :
    Measurable fun ω => ∑ᶠ i ∈ A ω, f i ω := by
  classical
  let B : Ω → Set ℕ := fun ω => {i | i ∈ A ω ∧ f i ω ≠ 0}
  have hB : ∀ i, Measurable fun ω => i ∈ B ω := fun i =>
    (hA i).and ((hf i).eq measurable_const).not
  let T : Set Ω := {ω | (B ω).Finite}
  have hT : MeasurableSet T := measurableSet_setOfPred.2 (rbg_measurable_finite hB)
  let C : Ω → Set ℕ := fun ω => {i | i ∈ B ω ∧ (B ω).Finite}
  have hC : ∀ i, Measurable fun ω => i ∈ C ω := fun i => (hB i).and (rbg_measurable_finite hB)
  have hCfin : ∀ ω, (C ω).Finite := by
    intro ω
    by_cases h : (B ω).Finite
    · exact h.subset fun i hi => hi.1
    · convert finite_empty
      exact eq_empty_iff_forall_notMem.2 fun i hi => h hi.2
  have he : (fun ω => ∑ᶠ i ∈ A ω, f i ω) = fun ω => ∑ᶠ i ∈ C ω, f i ω := by
    funext ω
    have h1 : ∑ᶠ i ∈ A ω, f i ω = ∑ᶠ i ∈ B ω, f i ω := by
      refine finsum_mem_inter_support_eq' _ _ _ fun i hi => ?_
      exact ⟨fun h => ⟨h, hi⟩, fun h => h.1⟩
    rw [h1]
    by_cases h : (B ω).Finite
    · have : C ω = B ω := by
        ext i
        exact ⟨fun hi => hi.1, fun hi => ⟨hi, h⟩⟩
      rw [this]
    · have : C ω = ∅ := eq_empty_iff_forall_notMem.2 fun i hi => h hi.2
      rw [this, finsum_mem_empty]
      refine finsum_mem_eq_zero_of_infinite ?_
      have hs : B ω ∩ Function.support (fun i => f i ω) = B ω :=
        inter_eq_left.2 fun i hi => hi.2
      rw [hs]
      exact h
  rw [he]
  exact rbg_measurable_finsum hC hCfin hf

/-- The extended cardinality of a random set of indices. -/
theorem rbg_measurable_encard {A : Ω → Set ℕ} (hA : ∀ i, Measurable fun ω => i ∈ A ω) :
    Measurable fun ω => (A ω).encard := by
  have h : ∀ m : ℕ, Measurable fun ω => (m : ℕ∞) ≤ (A ω).encard := by
    intro m
    have he : (fun ω => (m : ℕ∞) ≤ (A ω).encard) =
        fun ω => ∃ F : Finset ℕ, F.card = m ∧ ∀ i, i ∈ F → i ∈ A ω := by
      funext ω
      refine propext ⟨fun hm => ?_, fun ⟨F, hF, hFA⟩ => ?_⟩
      · obtain ⟨T, hTA, hTc⟩ := exists_subset_encard_eq hm
        have hfin := finite_of_encard_eq_coe hTc
        refine ⟨hfin.toFinset, ?_, fun i hi => hTA (hfin.mem_toFinset.1 hi)⟩
        have := hfin.encard_eq_coe_toFinset_card
        rw [hTc] at this
        exact_mod_cast this.symm
      · have : (F : Set ℕ).encard ≤ (A ω).encard := encard_le_encard fun i hi => hFA i hi
        rwa [encard_coe_eq_coe_finsetCard, hF] at this
    rw [he]
    exact Measurable.exists fun F => measurable_const.and
      (Measurable.forall fun i => measurable_const.imp (hA i))
  refine measurable_to_countable' fun x => ?_
  induction x using ENat.recTopCoe with
  | top =>
    have he : (fun ω => (A ω).encard) ⁻¹' {⊤} = ⋂ m : ℕ, {ω | (m : ℕ∞) ≤ (A ω).encard} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
      exact ENat.eq_top_iff_forall_ge
    rw [he]
    exact MeasurableSet.iInter fun m => measurableSet_setOfPred.2 (h m)
  | coe m =>
    have he : (fun ω => (A ω).encard) ⁻¹' {(m : ℕ∞)} =
        {ω | (m : ℕ∞) ≤ (A ω).encard} \ {ω | ((m + 1 : ℕ) : ℕ∞) ≤ (A ω).encard} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
      rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top m), not_lt]
      exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
    rw [he]
    exact (measurableSet_setOfPred.2 (h m)).diff (measurableSet_setOfPred.2 (h (m + 1)))

/-- The cardinality (`0` for infinite sets) of a random set of indices. -/
theorem rbg_measurable_ncard {A : Ω → Set ℕ} (hA : ∀ i, Measurable fun ω => i ∈ A ω) :
    Measurable fun ω => (A ω).ncard :=
  (measurable_from_top (f := ENat.toNat)).comp (rbg_measurable_encard hA)

/-! ### Removing repetitions from a listing -/

/-- The indices of `S ω` whose value does not occur earlier. -/
@[expose] def rbgFirst {Z : Type*} (g : ℕ → Z) (S : Set ℕ) : Set ℕ :=
  {i | i ∈ S ∧ ∀ k, k < i → k ∈ S → g k ≠ g i}

theorem rbgFirst_subset {Z : Type*} (g : ℕ → Z) (S : Set ℕ) : rbgFirst g S ⊆ S :=
  fun _ h => h.1

theorem rbgFirst_injOn {Z : Type*} (g : ℕ → Z) (S : Set ℕ) : InjOn g (rbgFirst g S) := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hlt | heq | hlt
  · exact absurd h (hj.2 i hlt hi.1)
  · exact heq
  · exact absurd h.symm (hi.2 j hlt hj.1)

theorem rbgFirst_image {Z : Type*} (g : ℕ → Z) (S : Set ℕ) : g '' rbgFirst g S = g '' S := by
  classical
  refine Subset.antisymm (image_mono (rbgFirst_subset g S)) ?_
  rintro _ ⟨i, hi, rfl⟩
  have hex : ∃ k, k ∈ S ∧ g k = g i := ⟨i, hi, rfl⟩
  refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, fun k hk hkS h => ?_⟩, (Nat.find_spec hex).2⟩
  exact Nat.find_min hex hk ⟨hkS, h.trans (Nat.find_spec hex).2⟩

theorem rbg_measurable_first {Z : Type*} {g : Ω → ℕ → Z} {S : Ω → Set ℕ}
    (hS : ∀ i, Measurable fun ω => i ∈ S ω)
    (heq : ∀ i j, Measurable fun ω => g ω i = g ω j) (i : ℕ) :
    Measurable fun ω => i ∈ rbgFirst (g ω) (S ω) :=
  (hS i).and (Measurable.forall fun k => measurable_const.imp ((hS k).imp (heq k i).not))

/-! ### Listings of random countable sets -/

/-- `X` is listed: there are countably many measurable maps `ℓ i` and measurable membership
events `i ∈ S ω` with `ℓ` injective on `S ω` and with image `X ω`. -/
@[expose] def RbgListed {Z : Type*} [MeasurableSpace Z] (X : Ω → Set Z) : Prop :=
  ∃ (ℓ : ℕ → Ω → Z) (S : Ω → Set ℕ), (∀ i, Measurable (ℓ i)) ∧
    (∀ i, Measurable fun ω => i ∈ S ω) ∧ (∀ ω, InjOn (fun i => ℓ i ω) (S ω)) ∧
    ∀ ω, (fun i => ℓ i ω) '' S ω = X ω

/-- Listing of a set given by any countably indexed family, with repetitions. -/
theorem rbg_listed_of_family {Z : Type*} [MeasurableSpace Z] [Nonempty Z] [MeasurableEq Z]
    {J : Type*} [Countable J] {X : Ω → Set Z} {ℓ : J → Ω → Z} {S : Ω → Set J}
    (hℓ : ∀ i, Measurable (ℓ i)) (hS : ∀ i, Measurable fun ω => i ∈ S ω)
    (hX : ∀ ω, (fun i => ℓ i ω) '' S ω = X ω) : RbgListed X := by
  classical
  obtain ⟨z0⟩ := ‹Nonempty Z›
  have := Encodable.ofCountable J
  let m : ℕ → Ω → Z := fun n ω => (Encodable.decode (α := J) n).elim z0 fun j => ℓ j ω
  let T : Ω → Set ℕ := fun ω => {n | ∃ j, j ∈ S ω ∧ Encodable.encode j = n}
  have hm : ∀ n, Measurable (m n) := by
    intro n
    simp only [m]
    cases Encodable.decode (α := J) n with
    | none => exact measurable_const
    | some j => exact hℓ j
  have hT : ∀ n, Measurable fun ω => n ∈ T ω := fun n =>
    Measurable.exists fun j => (hS j).and measurable_const
  have himg : ∀ ω, (fun n => m n ω) '' T ω = X ω := by
    intro ω
    rw [← hX ω]
    ext z
    constructor
    · rintro ⟨n, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, by simp [m]⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Encodable.encode j, ⟨j, hj, rfl⟩, by simp [m]⟩
  refine ⟨m, fun ω => rbgFirst (fun n => m n ω) (T ω), hm,
    rbg_measurable_first hT fun i j => (hm i).eq (hm j),
    fun ω => rbgFirst_injOn _ _, fun ω => ?_⟩
  rw [rbgFirst_image, himg]

/-- Re-indexing of an injective countably indexed listing. -/
theorem rbg_listed_of_injOn {Z : Type*} [MeasurableSpace Z] [Nonempty Z]
    {J : Type*} [Countable J] {X : Ω → Set Z} {ℓ : J → Ω → Z} {S : Ω → Set J}
    (hℓ : ∀ i, Measurable (ℓ i)) (hS : ∀ i, Measurable fun ω => i ∈ S ω)
    (hinj : ∀ ω, InjOn (fun i => ℓ i ω) (S ω))
    (hX : ∀ ω, (fun i => ℓ i ω) '' S ω = X ω) : RbgListed X := by
  classical
  obtain ⟨z0⟩ := ‹Nonempty Z›
  have := Encodable.ofCountable J
  let m : ℕ → Ω → Z := fun n ω => (Encodable.decode (α := J) n).elim z0 fun j => ℓ j ω
  let T : Ω → Set ℕ := fun ω => {n | ∃ j, j ∈ S ω ∧ Encodable.encode j = n}
  have hm : ∀ n, Measurable (m n) := by
    intro n
    simp only [m]
    cases Encodable.decode (α := J) n with
    | none => exact measurable_const
    | some j => exact hℓ j
  have hT : ∀ n, Measurable fun ω => n ∈ T ω := fun n =>
    Measurable.exists fun j => (hS j).and measurable_const
  have hval : ∀ ω j, m (Encodable.encode j) ω = ℓ j ω := fun ω j => by simp [m]
  refine ⟨m, T, hm, hT, fun ω => ?_, fun ω => ?_⟩
  · rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩ h
    change m (Encodable.encode j) ω = m (Encodable.encode k) ω at h
    rw [hval, hval] at h
    rw [hinj ω hj hk h]
  · rw [← hX ω]
    ext z
    constructor
    · rintro ⟨n, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, (hval ω j).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Encodable.encode j, ⟨j, hj, rfl⟩, hval ω j⟩

/-- A quantifier over a listed set is an event if the predicate is an event on each listing
entry. -/
theorem rbg_measurable_exists_listing {Z : Type*} {X : Ω → Set Z} {ℓ : ℕ → Ω → Z}
    {S : Ω → Set ℕ} (hS : ∀ i, Measurable fun ω => i ∈ S ω)
    (hX : ∀ ω, (fun i => ℓ i ω) '' S ω = X ω) (P : Ω → Z → Prop)
    (hP : ∀ i, Measurable fun ω => P ω (ℓ i ω)) : Measurable fun ω => ∃ z ∈ X ω, P ω z := by
  have he : (fun ω => ∃ z ∈ X ω, P ω z) = fun ω => ∃ i, i ∈ S ω ∧ P ω (ℓ i ω) := by
    funext ω
    rw [← hX ω]
    exact propext ⟨fun ⟨_, ⟨i, hi, rfl⟩, h⟩ => ⟨i, hi, h⟩,
      fun ⟨i, hi, h⟩ => ⟨_, ⟨i, hi, rfl⟩, h⟩⟩
  rw [he]
  exact Measurable.exists fun i => (hS i).and (hP i)

end IsotropicDrift.Proofs.RecordsBorelGroups

end
