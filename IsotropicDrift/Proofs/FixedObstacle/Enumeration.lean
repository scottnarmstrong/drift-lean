/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Bases

/-!
# Enumerating finite restrictions of counting configurations

Singleton tests in a countable basis recover the points of every finite
restriction. Keeping the first occurrence makes the active entries distinct.
-/

public section

open Set MeasureTheory

namespace IsotropicDrift.Construction

variable {X : Type*} [MeasurableSpace X]

theorem measurable_config_count {E : Set X} (hE : MeasurableSet E) :
    @Measurable (Set X) ℕ∞ (configSigma X) _ (fun L => (L ∩ E).encard) :=
  (comap_measurable _).mono
    (le_iSup₂ (f := fun F (_ : MeasurableSet F) =>
      MeasurableSpace.comap (fun L : Set X => (L ∩ F).encard) inferInstance) E hE) le_rfl

private theorem exists_measurable_singleton_read {E : Set X} (hE : MeasurableSet E) :
    ∃ f : Set X → Unit ⊕ X, @Measurable _ _ (configSigma X) _ f ∧
      ∀ L x, (f L = .inr x ↔ L ∩ E = {x}) := by
  classical
  let : MeasurableSpace (Set X) := configSigma X
  let good (L : Set X) := (L ∩ E).encard = 1
  have hgood : MeasurableSet {L | good L} :=
    measurable_config_count hE (measurableSet_singleton 1)
  have hw (L : Set X) (h : good L) : ∃ x, L ∩ E = {x} := encard_eq_one.mp h
  let f (L : Set X) : Unit ⊕ X := if h : good L then .inr (hw L h).choose else .inl ()
  have hf (L : Set X) (x : X) : f L = .inr x ↔ L ∩ E = {x} := by
    by_cases h : good L
    · have hh := (hw L h).choose_spec
      simp only [f, dite_eq_left h, Sum.inr.injEq]
      exact ⟨fun he => hh.trans (congrArg singleton he),
        fun he => singleton_injective (hh.symm.trans he)⟩
    · simp only [f, dite_eq_right h, reduceCtorEq, false_iff]
      exact fun he => h (encard_eq_one.mpr ⟨x, he⟩)
  refine ⟨f, ?_, hf⟩
  intro T hT
  let L₀ : Set (Set X) := if Sum.inl () ∈ T then {L | good L}ᶜ else ∅
  have hL₀ : MeasurableSet L₀ := by
    unfold L₀
    split
    · exact hgood.compl
    · exact MeasurableSet.empty
  let W : Set X := E ∩ Sum.inr ⁻¹' T
  have hW : MeasurableSet W := hE.inter (measurable_inr hT)
  have hmeas : MeasurableSet {L | good L ∧ (L ∩ W).encard = 1} :=
    hgood.inter (measurable_config_count hW (measurableSet_singleton 1))
  have he : f ⁻¹' T = L₀ ∪ {L | good L ∧ (L ∩ W).encard = 1} := by
    ext L
    by_cases h : good L
    · have hc := (hw L h).choose_spec
      have hEq : L ∩ W = ({(hw L h).choose} : Set X) ∩ Sum.inr ⁻¹' T := by
        unfold W
        rw [← inter_assoc]
        exact congrArg (fun S => S ∩ Sum.inr ⁻¹' T) hc
      have h₀ : L ∉ L₀ := by
        unfold L₀
        split <;> simp [h]
      rw [mem_union, or_iff_right h₀]
      change f L ∈ T ↔ good L ∧ (L ∩ W).encard = 1
      simp only [f, dite_eq_left h, h, true_and, hEq]
      by_cases hh : Sum.inr (hw L h).choose ∈ T
      · have hs : ({(hw L h).choose} : Set X) ∩ Sum.inr ⁻¹' T = {(hw L h).choose} :=
          inter_eq_left.mpr (singleton_subset_iff.mpr hh)
        rw [hs, encard_singleton]
        exact ⟨fun _ => rfl, fun _ => hh⟩
      · have hm : ({(hw L h).choose} : Set X) ∩ Sum.inr ⁻¹' T = ∅ := by
          ext x
          constructor
          · rintro ⟨rfl, hx⟩
            exact (hh hx).elim
          · exact False.elim
        rw [hm, encard_empty]
        simp only [hh, zero_ne_one]
    · have hf₀ : f L = .inl () := by simp only [f, dite_eq_right h]
      rw [mem_preimage, hf₀, mem_union, or_iff_left (show L ∉ {L | good L ∧
        (L ∩ W).encard = 1} from fun hl => h hl.1)]
      unfold L₀
      split
      · exact ⟨fun _ => h, fun _ => by assumption⟩
      · exact ⟨fun hT => by contradiction, False.elim⟩
  rw [he]
  exact hL₀.union hmeas

private theorem exists_basis_reads [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    {C : Set X} (hC : MeasurableSet C) :
    ∃ f : ℕ → Set X → Unit ⊕ X, (∀ n, @Measurable _ _ (configSigma X) _ (f n)) ∧
      ∀ L, (L ∩ C).Finite → {x | ∃ i, f i L = .inr x} = L ∩ C := by
  classical
  let U (n : ℕ) : Set X := match (Encodable.decode n : Option ↥(TopologicalSpace.countableBasis X)) with
    | none => ∅
    | some b => b.val
  have hU (n : ℕ) : MeasurableSet (C ∩ U n) := by
    apply hC.inter
    unfold U
    split
    · exact MeasurableSet.empty
    · rename_i b _
      exact (TopologicalSpace.isOpen_of_mem_countableBasis b.property).measurableSet
  choose f hf hread using fun n => exists_measurable_singleton_read (hU n)
  refine ⟨f, hf, ?_⟩
  intro L hfin
  ext x
  constructor
  · rintro ⟨i, hi⟩
    have hx : x ∈ L ∩ (C ∩ U i) := (hread i L x).mp hi ▸ mem_singleton x
    exact ⟨hx.1, hx.2.1⟩
  · intro hx
    have hopen : IsOpen ((L ∩ C) \ {x})ᶜ := (hfin.sdiff.isClosed).isOpen_compl
    have hxc : x ∈ ((L ∩ C) \ {x})ᶜ := fun h => h.2 (mem_singleton x)
    obtain ⟨B, hB, hxB, hsub⟩ :=
      (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hxc hopen
    let i := Encodable.encode (⟨B, hB⟩ : TopologicalSpace.countableBasis X)
    have hi : U i = B := by simp only [i, U, Encodable.encodek]
    refine ⟨i, (hread i L x).mpr ?_⟩
    rw [hi]
    ext y
    constructor
    · rintro ⟨hyL, hyC, hyB⟩
      by_contra hn
      exact hsub hyB ⟨⟨hyL, hyC⟩, hn⟩
    · rintro rfl
      exact ⟨hx.1, hx.2, hxB⟩

theorem measurableSet_sum_eq_fun {Z : Type*} [MeasurableSpace Z] [MeasurableEq X]
    (x₀ : X) {f g : Z → Unit ⊕ X} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {z | f z = g z} := by
  let tag : Unit ⊕ X → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let val : Unit ⊕ X → X := Sum.elim (fun _ => x₀) id
  have ht : Measurable tag := measurable_const.sumElim measurable_const
  have hv : Measurable val := measurable_const.sumElim measurable_id
  have hi : Function.Injective (fun z => (tag z, val z)) := by
    intro p q h
    cases p <;> cases q
    · congr
    · exact Bool.noConfusion (show false = true from congrArg Prod.fst h)
    · exact Bool.noConfusion (show true = false from congrArg Prod.fst h)
    · exact congrArg Sum.inr (congrArg Prod.snd h)
  convert (measurableSet_eq_fun (ht.comp hf) (ht.comp hg)).inter
    (measurableSet_eq_fun (hv.comp hf) (hv.comp hg)) using 1
  ext z
  exact ⟨fun h => ⟨congrArg tag h, congrArg val h⟩, fun h => hi (Prod.ext h.1 h.2)⟩

theorem exists_measurable_finite_enumeration [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (x₀ : X)
    {C : Set X} (hC : MeasurableSet C) :
    ∃ f : ℕ → Set X → Unit ⊕ X, (∀ n, @Measurable _ _ (configSigma X) _ (f n)) ∧
      ∀ L, (L ∩ C).Finite →
        {x | ∃ i, f i L = .inr x} = L ∩ C ∧
        (∀ i j x, f i L = .inr x → f j L = .inr x → i = j) ∧
        {i | f i L ≠ .inl ()}.Finite := by
  classical
  let : MeasurableSpace (Set X) := configSigma X
  obtain ⟨f, hf, hcover⟩ := exists_basis_reads hC
  let first (i : ℕ) (L : Set X) : Prop := ∀ j < i, f j L ≠ f i L
  let g (i : ℕ) (L : Set X) := if first i L then f i L else Sum.inl ()
  have hg (i : ℕ) : Measurable (g i) := by
    refine Measurable.ite ?_ (hf i) measurable_const
    have hm (j : ℕ) : MeasurableSet {L | j < i → f j L ≠ f i L} := by
      by_cases hj : j < i
      · simpa only [hj, true_implies] using
          (show MeasurableSet {L | ¬ f j L = f i L} from (measurableSet_sum_eq_fun x₀ (hf j) (hf i)).compl)
      · simp only [hj, false_implies, ofPred_true, MeasurableSet.univ]
    convert MeasurableSet.iInter hm using 1
    ext L
    simp only [first, mem_iInter]
    rfl
  refine ⟨g, hg, fun L hfin => ?_⟩
  have hR : {x | ∃ i, g i L = .inr x} = L ∩ C := by
    rw [← hcover L hfin]
    ext x
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : first i L
      · exact ⟨i, by simpa only [g, ite_eq_left h] using hi⟩
      · simp only [g, ite_eq_right h, reduceCtorEq] at hi
    · intro hx
      let i := Nat.find hx
      have hi : f i L = .inr x := Nat.find_spec hx
      have hfirst : first i L := fun j hj he => Nat.find_min hx hj (he.trans hi)
      exact ⟨i, by simp only [g, ite_eq_left hfirst, hi]⟩
  have hinj : ∀ i j x, g i L = .inr x → g j L = .inr x → i = j := by
    intro i j x hi hj
    have hImp (l : ℕ) (hl : g l L = .inr x) : first l L ∧ f l L = .inr x := by
      unfold g at hl
      split at hl
      · exact ⟨by assumption, hl⟩
      · contradiction
    obtain ⟨hi₀, hi₁⟩ := hImp i hi
    obtain ⟨hj₀, hj₁⟩ := hImp j hj
    apply le_antisymm
    · exact le_of_not_gt (fun h => hi₀ j h (hj₁.trans hi₁.symm))
    · exact le_of_not_gt (fun h => hj₀ i h (hi₁.trans hj₁.symm))
  refine ⟨hR, hinj, ?_⟩
  let value (i : ℕ) : X := (g i L).elim (fun _ => x₀) id
  have hvalue {i : ℕ} (hi : g i L ≠ .inl ()) : g i L = .inr (value i) := by
    cases h : g i L with
    | inl u => exact (hi (by cases u; exact h)).elim
    | inr x => simp only [value, h, Sum.elim_inr, id_eq]
  apply hfin.of_injOn (f := value)
  · intro i hi
    exact hR ▸ ⟨i, hvalue hi⟩
  · intro i hi j hj he
    exact hinj i j _ (hvalue hi) (he.symm ▸ hvalue hj)

end IsotropicDrift.Construction
