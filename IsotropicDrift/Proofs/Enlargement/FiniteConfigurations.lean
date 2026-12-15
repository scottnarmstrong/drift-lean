/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Topology.Bases

/-!
# Measurable finite configuration evaluation

A countable basis supplies windows that isolate the finitely many points.
On the event described by one such tuple of windows, each point is selected
measurably by its singleton count. The events cover finite configurations.
-/

public section

open Set MeasureTheory
open scoped ENat

namespace IsotropicDrift.Construction

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_configuration_count {F : Ω → Set X}
    (hF : @Measurable Ω (Set X) _ (configSigma X) F)
    {E : Set X} (hE : MeasurableSet E) : Measurable fun x => (F x ∩ E).encard := by
  have h : @Measurable (Set X) ℕ∞ (configSigma X) _ (fun C => (C ∩ E).encard) := by
    apply Measurable.of_comap_le
    exact le_iSup_of_le E (le_iSup_of_le hE le_rfl)
  exact h.comp hF

theorem measurable_of_configuration_counts {F : Ω → Set X}
    (h : ∀ E : Set X, MeasurableSet E → Measurable (fun x => (F x ∩ E).encard)) :
    @Measurable Ω (Set X) _ (configSigma X) F := by
  apply Measurable.of_le_map
  apply iSup_le
  intro E
  apply iSup_le
  intro hE
  have hm : @Measurable Ω (Set X) _ (MeasurableSpace.comap (fun C : Set X => (C ∩ E).encard)
      inferInstance) F := measurable_comap_iff.2 (h E hE)
  exact hm.le_map

theorem measurable_configuration_image_inter {Z : Type*} [MeasurableSpace Z]
    {F : Ω → Set X} (hF : @Measurable Ω (Set X) _ (configSigma X) F)
    {g : X → Z} (hg : Measurable g) (hi : Function.Injective g)
    {A : Set X} (hA : MeasurableSet A) :
    @Measurable Ω (Set Z) _ (configSigma Z) (fun x => g '' (F x ∩ A)) := by
  apply measurable_of_configuration_counts
  intro E hE
  have h := measurable_configuration_count hF (hA.inter (hE.preimage hg))
  convert h using 1
  funext x
  rw [← image_inter_preimage, inter_assoc, hi.encard_image]

private theorem measurableSet_forall_countable {ι : Type*} [Countable ι] {p : ι → Ω → Prop}
    (h : ∀ i, MeasurableSet {x | p i x}) : MeasurableSet {x | ∀ i, p i x} := by
  have he : {x | ∀ i, p i x} = ⋂ i, {x | p i x} := by ext x; exact mem_iInter.symm
  rw [he]
  exact MeasurableSet.iInter h

private theorem meas_of_countable_cover {ι : Type*} [Countable ι] {f : Ω → Y}
    {U : ι → Set Ω} (hU : ∀ i, MeasurableSet (U i)) (hcover : ⋃ i, U i = univ)
    (hf : ∀ i, Measurable (fun x : U i => f x.val)) : Measurable f := by
  intro E hE
  have he : f ⁻¹' E = ⋃ i, Subtype.val '' ((fun x : U i => f x.val) ⁻¹' E) := by
    ext x
    constructor
    · intro hx
      have hu : x ∈ ⋃ i, U i := hcover ▸ mem_univ x
      obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨i, ⟨⟨x, hi⟩, hx, rfl⟩⟩
    · intro hx
      obtain ⟨i, ⟨y, hy, rfl⟩⟩ := mem_iUnion.mp hx
      exact hy
  rw [he]
  exact MeasurableSet.iUnion fun i => (MeasurableEmbedding.subtype_coe (hU i)).measurableSet_image.2
    (hf i hE)

private theorem measOfSingletonCount {A : Set X} {F : Ω → Set X}
    (hF : @Measurable Ω (Set X) _ (configSigma X) F) (hA : MeasurableSet A)
    {b : Ω → X} (hb : ∀ ω, F ω ∩ A = {b ω}) :
    Measurable b := by
  intro E hE
  have hc := (measurable_configuration_count hF (hA.inter hE))
    (measurableSet_singleton (1 : ℕ∞))
  have he : b ⁻¹' E = (fun ω => (F ω ∩ (A ∩ E)).encard) ⁻¹' {1} := by
    ext ω
    rw [mem_preimage, mem_preimage, mem_singleton_iff, ← inter_assoc, hb]
    by_cases h : b ω ∈ E
    · rw [singleton_inter_of_mem h, encard_singleton]
      exact ⟨fun _ => rfl, fun _ => h⟩
    · rw [singleton_inter_of_notMem h, encard_empty]
      exact ⟨fun hn => (h hn).elim, fun hn => (zero_ne_one hn).elim⟩
  rwa [he]

/-- To prove a function of a finite configuration measurable, it suffices
to evaluate it measurably on finite enumerations, each with distinct entries. -/
theorem measurable_of_finite_configuration [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]
    {F : Ω → Set X} (hF : @Measurable Ω (Set X) _ (configSigma X) F)
    (hfin : ∀ ω, (F ω).Finite) {f : Ω → Y}
    (hEval : ∀ n : ℕ, ∃ g : (Fin n → X) → Y, Measurable g ∧
      ∀ ω e, Function.Injective e → range e = F ω → f ω = g e) :
    Measurable f := by
  classical
  obtain ⟨S, hS, _, hBasis⟩ := TopologicalSpace.exists_countable_basis X
  let ι := Σ n : ℕ, Fin n → S
  let : Countable S := hS
  let V (a : ι) (i : Fin a.1) : Set X := (a.2 i).val
  have hV (a : ι) (i : Fin a.1) : MeasurableSet (V a i) :=
    (hBasis.isOpen (a.2 i).property).measurableSet
  let U (a : ι) : Set Ω := {ω |
    (∀ i, (F ω ∩ V a i).encard = 1) ∧
    (∀ i j, i ≠ j → (F ω ∩ (V a i ∩ V a j)).encard = 0) ∧
    (F ω ∩ (⋃ i, V a i)ᶜ).encard = 0}
  have hU (a : ι) : MeasurableSet (U a) := by
    apply MeasurableSet.inter
    · exact measurableSet_forall_countable fun i =>
        measurable_configuration_count hF (hV a i) (measurableSet_singleton 1)
    · apply MeasurableSet.inter
      · apply measurableSet_forall_countable
        intro i
        apply measurableSet_forall_countable
        intro j
        by_cases he : i = j
        · simp only [he, ne_eq, not_true_eq_false, false_implies, ofPred_true, MeasurableSet.univ]
        · simp only [he, ne_eq, not_false_eq_true, true_implies]
          exact measurable_configuration_count hF ((hV a i).inter (hV a j)) (measurableSet_singleton 0)
      · exact measurable_configuration_count hF (MeasurableSet.iUnion (hV a) |>.compl)
          (measurableSet_singleton 0)
  have hcover : ⋃ a, U a = univ := by
    apply eq_univ_of_forall
    intro ω
    let : Fintype (F ω) := (hfin ω).fintype
    let n := Fintype.card (F ω)
    let e : Fin n ≃ F ω := (Fintype.equivFin (F ω)).symm
    have hx (i : Fin n) :
        ∃ B : S, (e i).val ∈ B.val ∧ F ω ∩ B.val = {(e i).val} := by
      let W : Set X := (F ω \ {(e i).val})ᶜ
      have hW : IsOpen W := ((hfin ω).subset sdiff_subset).isClosed.isOpen_compl
      have hmem : (e i).val ∈ W := fun h => h.2 (mem_singleton _)
      obtain ⟨B, hB, hBe, hBW⟩ := hBasis.exists_subset_of_mem_open hmem hW
      refine ⟨⟨B, hB⟩, hBe, ?_⟩
      ext z
      constructor
      · rintro ⟨hz, hzB⟩
        by_contra hn
        exact hBW hzB ⟨hz, hn⟩
      · rintro rfl
        exact ⟨(e i).property, hBe⟩
    choose B hBe hSingle using hx
    refine mem_iUnion.mpr ⟨⟨n, B⟩, ?_⟩
    refine ⟨fun i => by rw [show V ⟨n, B⟩ i = (B i).val from rfl, hSingle i, encard_singleton], ?_, ?_⟩
    · intro i j hne
      apply encard_eq_zero.2
      apply eq_empty_iff_forall_notMem.2
      rintro z ⟨hz, hzi, hzj⟩
      have hi : z ∈ F ω ∩ (B i).val := ⟨hz, hzi⟩
      have hj : z ∈ F ω ∩ (B j).val := ⟨hz, hzj⟩
      rw [hSingle i, mem_singleton_iff] at hi
      rw [hSingle j, mem_singleton_iff] at hj
      exact hne (e.injective (Subtype.ext (hi.symm.trans hj)))
    · apply encard_eq_zero.2
      apply eq_empty_iff_forall_notMem.2
      rintro z ⟨hz, hz'⟩
      let i := e.symm ⟨z, hz⟩
      have he : e i = ⟨z, hz⟩ := e.apply_symm_apply _
      have hzB := hBe i
      rw [he] at hzB
      exact hz' (mem_iUnion.mpr ⟨i, hzB⟩)
  apply meas_of_countable_cover hU hcover
  intro a
  let Fa (ω : U a) := F ω.val
  have hFa : @Measurable (U a) (Set X) _ (configSigma X) Fa :=
    hF.comp measurable_subtype_coe
  let sel (i : Fin a.1) (ω : U a) : X :=
    (encard_eq_one.mp (ω.property.1 i)).choose
  have hSingle (i : Fin a.1) (ω : U a) : Fa ω ∩ V a i = {sel i ω} :=
    (encard_eq_one.mp (ω.property.1 i)).choose_spec
  let e (ω : U a) (i : Fin a.1) := sel i ω
  have he : Measurable e := measurable_pi_iff.mpr fun i => measOfSingletonCount hFa (hV a i) (hSingle i)
  have hmem (ω : U a) (i : Fin a.1) : e ω i ∈ Fa ω ∩ V a i := hSingle i ω ▸ mem_singleton _
  have hInj (ω : U a) : Function.Injective (e ω) := by
    intro i j hij
    by_contra hne
    have h := encard_eq_zero.mp (ω.property.2.1 i j hne)
    have hi := hmem ω i
    have hj := hmem ω j
    have H : e ω i ∈ Fa ω ∩ (V a i ∩ V a j) := ⟨hi.1, hi.2, hij ▸ hj.2⟩
    exact notMem_empty _ (h ▸ H)
  have hRange (ω : U a) : range (e ω) = F ω.val := by
    apply Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      exact (hmem ω i).1
    · intro x hx
      have h := encard_eq_zero.mp ω.property.2.2
      have hv : x ∈ ⋃ i, V a i := by
        by_contra hx'
        exact notMem_empty _ (h ▸ (show x ∈ Fa ω ∩ (⋃ i, V a i)ᶜ from ⟨hx, hx'⟩))
      obtain ⟨i, hi⟩ := mem_iUnion.mp hv
      exact ⟨i, (mem_singleton_iff.mp (hSingle i ω ▸ ⟨hx, hi⟩)).symm⟩
  obtain ⟨g, hg, hgEq⟩ := hEval a.1
  have heq : (fun ω : U a => f ω.val) = g ∘ e :=
    funext fun ω => hgEq ω.val (e ω) (hInj ω) (hRange ω)
  rw [heq]
  exact hg.comp he

end IsotropicDrift.Construction

end
