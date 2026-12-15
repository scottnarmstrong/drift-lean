/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Clearing.AnnularOperator
import IsotropicDrift.Proofs.Clearing.AnnularPadding
import IsotropicDrift.Proofs.Clearing.LabelEnumeration
import IsotropicDrift.Proofs.Clearing.MeasurableProcessed
import IsotropicDrift.Proofs.Clearing.RemovalRelabel
import Mathlib.Tactic.Positivity

/-! # The Borel pieces on which the processed balls are fixed

On each of countably many Borel sets of configurations the encounter list is
indexed by a fixed finite set, with fixed generations and fixed processed
balls (Section 8). -/

public section

open PDE Set MeasureTheory Filter IsotropicDrift.Foundations
open IsotropicDrift.Foundations.Clearing
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {X : Type*} [MeasurableSpace X]

private theorem measurableSet_meets_annulus {c x : X → Vec d} {r R : X → ℝ}
    (hc : Measurable c) (hr : Measurable r) (hx : Measurable x) (hR : Measurable R) :
    MeasurableSet {a | (eBall (c a) (r a) ∩ clearAplus (x a) (R a)).Nonempty} := by
  let q := TopologicalSpace.denseSeq (Vec d)
  have hn (v : Vec d) {e : X → Vec d} (he : Measurable e) :
      Measurable fun a => vecEuclideanNorm (v - e a) :=
    continuous_vecEuclideanNorm.measurable.comp (measurable_const.sub he)
  have he : {a | (eBall (c a) (r a) ∩ clearAplus (x a) (R a)).Nonempty} =
      ⋃ i : ℕ, {a | vecEuclideanNorm (q i - c a) < r a} ∩
        ({a | 1.08 * R a < vecEuclideanNorm (q i - x a)} ∩
          {a | vecEuclideanNorm (q i - x a) < 1.62 * R a}) := by
    ext a
    rw [mem_iUnion]
    constructor
    · intro h
      have hopen : IsOpen (eBall (c a) (r a) ∩ clearAplus (x a) (R a)) := by
        refine IsOpen.inter ?_ (isOpen_eAnnulus _ _ _)
        exact isOpen_lt (continuous_vecEuclideanNorm.comp
          (continuous_id.sub continuous_const)) continuous_const
      obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq (Vec d)).exists_mem_open hopen h
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨q i, hi⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => (measurableSet_lt (hn _ hc) hr).inter
    ((measurableSet_lt (hR.const_mul _) (hn _ hx)).inter
      (measurableSet_lt (hn _ hx) (hR.const_mul _)))

private theorem label_eq_of_fields {u v : Label d} (h₁ : u.center = v.center)
    (h₂ : u.radius = v.radius) (h₃ : u.generation = v.generation) : u = v := by
  cases u
  cases v
  subst h₁ h₂ h₃
  rfl

/-- A countable Borel cover of the parameters such that on each piece the
encounter list, the generations and the processed balls are fixed, and the
centres and radii are measurable. -/
theorem exists_clearing_configuration_pieces
    (Bs : X → Set (Label d)) (hBs : Measurable[inferInstance, ballsSigma] Bs)
    (x : X → Vec d) (hx : Measurable x) (R : X → ℝ) (hR : Measurable R)
    (hRp : ∀ a, 0 < R a) (k : ℕ)
    (hloc : ∀ a, LocallyFinite (fun β : Bs a => eBall β.val.center β.val.radius))
    (hpos : ∀ a β, β ∈ Bs a → 0 < β.radius)
    (Fl : X → Finset (Label d))
    (hFl : ∀ a, (↑(Fl a) : Set (Label d)) =
      labelsMeeting (clearAplus (x a) (R a)) (Bs a)) :
    ∃ (Q : Type) (_ : Countable Q) (I : Q → Type) (_ : ∀ q, Finite (I q))
      (J : ∀ q, I q → ℕ) (P : ∀ q, Set (I q)) (S : Q → Set X)
      (lab : ∀ q, I q → X → Label d),
      (∀ q, MeasurableSet (S q)) ∧ (∀ a, ∃ q, a ∈ S q) ∧
      (∀ q i, Measurable (fun a => (lab q i a).center) ∧
        Measurable (fun a => (lab q i a).radius)) ∧
      ∀ q, ∀ a ∈ S q, ∃ e : I q ≃ Fl a, (∀ i, (e i).val = lab q i a) ∧
        (∀ i, J q i = (e i).val.generation) ∧
        (∀ i, i ∈ P q ↔ e i ∈ annularProcessed (Fl a) (x a) (R a) k) := by
  classical
  let A (a : X) := clearA (x a) (R a)
  -- enumeration of the balls
  obtain ⟨read, hread, hcover⟩ := exists_measurable_clearing_labels d
  let lab (m i : ℕ) (a : X) : Label d :=
    (read m i (Bs a)).elim (fun _ => ⟨0, 0, 0⟩) (fun v => ⟨v.1, v.2.1, v.2.2⟩)
  let live (m i : ℕ) (a : X) : Prop := read m i (Bs a) ≠ .inl ()
  let meets (m i : ℕ) (a : X) : Prop :=
    (eBall (lab m i a).center (lab m i a).radius ∩ clearAplus (x a) (R a)).Nonempty
  have hr (m i : ℕ) : Measurable fun a => read m i (Bs a) := (hread m i).comp hBs
  have hc (m i : ℕ) : Measurable fun a => (lab m i a).center := by
    have he : (fun a => (lab m i a).center) = fun a =>
        Sum.elim (fun _ => (0 : Vec d)) Prod.fst (read m i (Bs a)) := by
      funext a
      dsimp only [lab]
      cases read m i (Bs a) <;> rfl
    rw [he]
    exact (measurable_const.sumElim measurable_fst).comp (hr m i)
  have hρ (m i : ℕ) : Measurable fun a => (lab m i a).radius := by
    have he : (fun a => (lab m i a).radius) = fun a =>
        Sum.elim (fun _ => (0 : ℝ)) (fun v => v.2.1) (read m i (Bs a)) := by
      funext a
      dsimp only [lab]
      cases read m i (Bs a) <;> rfl
    rw [he]
    exact (measurable_const.sumElim measurable_snd.fst).comp (hr m i)
  have hj (m i : ℕ) : Measurable fun a => (lab m i a).generation := by
    have he : (fun a => (lab m i a).generation) = fun a =>
        Sum.elim (fun _ => (0 : ℕ)) (fun v => v.2.2) (read m i (Bs a)) := by
      funext a
      dsimp only [lab]
      cases read m i (Bs a) <;> rfl
    rw [he]
    exact (measurable_const.sumElim measurable_snd.snd).comp (hr m i)
  have hlive (m i : ℕ) : MeasurableSet {a | live m i a} := by
    have h₁ : MeasurableSet ({Sum.inl ()} : Set (Unit ⊕ (Vec d × ℝ × ℕ))) := by
      rw [measurableSet_sum_iff]
      constructor
      · exact MeasurableSet.of_discrete
      · rw [show Sum.inr ⁻¹' ({Sum.inl ()} : Set (Unit ⊕ (Vec d × ℝ × ℕ))) = ∅ by
          ext y
          simp]
        exact MeasurableSet.empty
    exact ((hr m i) h₁).compl
  have hmeets (m i : ℕ) : MeasurableSet {a | meets m i a} :=
    measurableSet_meets_annulus (hc m i) (hρ m i) hx hR
  have hlabel (a : X) (m i : ℕ) (h : live m i a) :
      lab m i a ∈ Bs a ∧ ‖(lab m i a).center‖ ≤ (m : ℝ) := by
    cases hv : read m i (Bs a) with
    | inl v => exact (h (by rw [hv])).elim
    | inr v =>
      have hm : v ∈ {v | ∃ l, read m l (Bs a) = .inr v} := ⟨i, hv⟩
      rw [hcover _ (hloc a) (hpos a) m] at hm
      obtain ⟨⟨β, hβ, hβv⟩, hn⟩ := hm
      have he : lab m i a = β := by
        dsimp only [lab]
        rw [hv, ← hβv]
        rfl
      rw [he]
      refine ⟨hβ, ?_⟩
      rw [← hβv] at hn
      exact hn
  have hfind (a : X) (β : Label d) (hβ : β ∈ Bs a) (m : ℕ) (hm : ‖β.center‖ ≤ (m : ℝ)) :
      ∃ i, live m i a ∧ lab m i a = β := by
    have hh : Label.toTuple β ∈ (Label.toTuple '' Bs a) ∩ {v | ‖v.1‖ ≤ (m : ℝ)} :=
      ⟨mem_image_of_mem _ hβ, hm⟩
    rw [← hcover _ (hloc a) (hpos a) m] at hh
    obtain ⟨i, hi⟩ := hh
    refine ⟨i, ?_, ?_⟩
    · change read m i (Bs a) ≠ .inl ()
      rw [hi]
      exact Sum.inr_ne_inl
    · dsimp only [lab]
      rw [hi]
      rfl
  -- the countably many pieces
  let Q := Σ m : ℕ, Σ s : Finset ℕ, (s → ℕ) × Finset s
  let S₀ (q : Q) : Set X :=
    ({a | ∀ i : q.2.1, live q.1 i.val a ∧ meets q.1 i.val a} ∩
      {a | ∀ i l : q.2.1, lab q.1 i.val a = lab q.1 l.val a → i = l}) ∩
    ({a | ∀ m' i', live m' i' a → meets m' i' a →
        ∃ i : q.2.1, lab q.1 i.val a = lab m' i' a} ∩
      {a | ∀ i : q.2.1, (lab q.1 i.val a).generation = q.2.2.1 i})
  have heq (m i m' i' : ℕ) : MeasurableSet {a | lab m i a = lab m' i' a} := by
    have he : {a | lab m i a = lab m' i' a} =
        {a | (lab m i a).center = (lab m' i' a).center} ∩
          ({a | (lab m i a).radius = (lab m' i' a).radius} ∩
            {a | (lab m i a).generation = (lab m' i' a).generation}) := by
      ext a
      constructor
      · intro h
        change lab m i a = lab m' i' a at h
        exact ⟨congrArg Label.center h, congrArg Label.radius h,
          congrArg Label.generation h⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact label_eq_of_fields h₁ h₂ h₃
    rw [he]
    exact (measurableSet_eq_fun (hc m i) (hc m' i')).inter
      ((measurableSet_eq_fun (hρ m i) (hρ m' i')).inter
        (measurableSet_eq_fun (hj m i) (hj m' i')))
  have hS₀ (q : Q) : MeasurableSet (S₀ q) := by
    refine ((?_ : MeasurableSet _).inter ?_).inter ((?_ : MeasurableSet _).inter ?_)
    · simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => (hlive _ _).inter (hmeets _ _)
    · simp only [ofPred_forall]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun l => ?_
      by_cases hil : i = l
      · simp only [hil, implies_true, ofPred_true, MeasurableSet.univ]
      · simp only [hil, imp_false]
        exact (heq _ _ _ _).compl
    · simp only [ofPred_forall]
      refine MeasurableSet.iInter fun m' => MeasurableSet.iInter fun i' => ?_
      have he : {a | live m' i' a → meets m' i' a →
            ∃ i : q.2.1, lab q.1 i.val a = lab m' i' a} =
          {a | live m' i' a}ᶜ ∪ ({a | meets m' i' a}ᶜ ∪
            ⋃ i : q.2.1, {a | lab q.1 i.val a = lab m' i' a}) := by
        ext a
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion, imp_iff_not_or]
      rw [he]
      exact (hlive _ _).compl.union ((hmeets _ _).compl.union
        (MeasurableSet.iUnion fun i => heq _ _ _ _))
    · simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_eq_fun (hj _ _) measurable_const
  let proc (q : Q) (a : X) : Set q.2.1 :=
    removalProcessed (fun i : q.2.1 => (lab q.1 i.val a).center)
      (fun i : q.2.1 => (lab q.1 i.val a).radius) q.2.2.1 k (closure (A a))
  let S (q : Q) : Set X := {a | a ∈ S₀ q ∧ ∀ i : q.2.1, i ∈ q.2.2.2 ↔ i ∈ proc q a}
  have hpos₀ (q : Q) (a : X) (ha : a ∈ S₀ q) (i : q.2.1) : 0 < (lab q.1 i.val a).radius :=
    hpos a _ (hlabel a _ _ (ha.1.1 i).1).1
  have hS (q : Q) : MeasurableSet (S q) := by
    have hsub : MeasurableSet {a : S₀ q | ∀ i : q.2.1, i ∈ q.2.2.2 ↔ i ∈ proc q a.val} := by
      simp only [ofPred_forall]
      refine MeasurableSet.iInter fun i => ?_
      have hm := measurableSet_clearing_processed (X := S₀ q)
        (fun a (i : q.2.1) => (lab q.1 i.val a.val).center)
        (fun a (i : q.2.1) => (lab q.1 i.val a.val).radius) q.2.2.1
        (fun a => x a.val) (fun a => R a.val)
        (fun i => (hc _ _).comp measurable_subtype_coe)
        (fun i => (hρ _ _).comp measurable_subtype_coe)
        (hx.comp measurable_subtype_coe) (hR.comp measurable_subtype_coe)
        (fun a i => hpos₀ q a.val a.property i) (fun a => hRp a.val) k i
      by_cases hi : i ∈ q.2.2.2
      · simp only [hi, true_iff]
        exact hm
      · simp only [hi, false_iff]
        exact hm.compl
    have he : S q = Subtype.val ''
        {a : S₀ q | ∀ i : q.2.1, i ∈ q.2.2.2 ↔ i ∈ proc q a.val} := by
      ext a
      constructor
      · rintro ⟨h₀, h₁⟩
        exact ⟨⟨a, h₀⟩, h₁, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b.property, hb⟩
    rw [he]
    exact (hS₀ q).subtype_image hsub
  have hScover (a : X) : ∃ q, a ∈ S q := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ β ∈ Fl a, ‖β.center‖ ≤ (m : ℝ) := by
      obtain ⟨M, hM⟩ := ((Fl a).image fun β => ‖β.center‖).bddAbove
      obtain ⟨m, hm⟩ := exists_nat_ge M
      exact ⟨m, fun β hβ => (hM (Finset.mem_image_of_mem _ hβ)).trans hm⟩
    have hF (β : Label d) : β ∈ Fl a ↔ β ∈ Bs a ∧
        (eBall β.center β.radius ∩ clearAplus (x a) (R a)).Nonempty := by
      rw [← Finset.mem_coe, hFl]
      rfl
    have hidx (β : Fl a) : ∃ i, live m i a ∧ lab m i a = β.val :=
      hfind a β.val ((hF _).mp β.property).1 m (hm _ β.property)
    choose idx hidxl hidxe using hidx
    let s : Finset ℕ := Finset.univ.image idx
    have hs (i : s) : ∃ β : Fl a, idx β = i.val := by
      obtain ⟨β, _, hβ⟩ := Finset.mem_image.mp i.property
      exact ⟨β, hβ⟩
    have hsF (i : s) : lab m i.val a ∈ Fl a := by
      obtain ⟨β, hβ⟩ := hs i
      rw [← hβ, hidxe]
      exact β.property
    let J (i : s) : ℕ := (lab m i.val a).generation
    let P : Finset s := Finset.univ.filter fun i => i ∈ removalProcessed
      (fun i : s => (lab m i.val a).center) (fun i : s => (lab m i.val a).radius) J k
      (closure (A a))
    refine ⟨⟨m, s, J, P⟩, ⟨⟨fun i => ?_, fun i l hil => ?_⟩, fun m' i' hl' hm' => ?_,
      fun _ => rfl⟩, fun i => ?_⟩
    · obtain ⟨β, hβ⟩ := hs i
      refine ⟨hβ ▸ hidxl β, ?_⟩
      exact ((hF _).mp (hsF i)).2
    · obtain ⟨β, hβ⟩ := hs i
      obtain ⟨γ, hγ⟩ := hs l
      change lab m i.val a = lab m l.val a at hil
      rw [← hβ, ← hγ, hidxe, hidxe] at hil
      apply Subtype.ext
      rw [← hβ, ← hγ, Subtype.ext hil]
    · have hmem : lab m' i' a ∈ Fl a := (hF _).mpr ⟨(hlabel a _ _ hl').1, hm'⟩
      let β : Fl a := ⟨_, hmem⟩
      exact ⟨⟨idx β, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, hidxe β⟩
    · exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  refine ⟨Q, inferInstance, fun q => q.2.1, fun q => inferInstance, fun q => q.2.2.1,
    fun q => ↑q.2.2.2, S, fun q i => lab q.1 i.val, hS, hScover,
    fun q i => ⟨hc _ _, hρ _ _⟩, fun q a ha => ?_⟩
  have hF (β : Label d) : β ∈ Fl a ↔ β ∈ Bs a ∧
      (eBall β.center β.radius ∩ clearAplus (x a) (R a)).Nonempty := by
    rw [← Finset.mem_coe, hFl]
    rfl
  have hmem (i : q.2.1) : lab q.1 i.val a ∈ Fl a :=
    (hF _).mpr ⟨(hlabel _ _ _ (ha.1.1.1 i).1).1, (ha.1.1.1 i).2⟩
  let e₀ (i : q.2.1) : Fl a := ⟨lab q.1 i.val a, hmem i⟩
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun i l h => ha.1.1.2 i l (congrArg Subtype.val h), fun β => ?_⟩
    obtain ⟨hβ, hmβ⟩ := (hF _).mp β.property
    obtain ⟨m', hm'⟩ := exists_nat_ge ‖β.val.center‖
    obtain ⟨i', hl, he⟩ := hfind a β.val hβ m' hm'
    have hmt : meets m' i' a := by
      dsimp only [meets]
      rw [he]
      exact hmβ
    obtain ⟨i, hi⟩ := ha.1.2.1 m' i' hl hmt
    exact ⟨i, Subtype.ext (hi.trans he)⟩
  let e : q.2.1 ≃ Fl a := Equiv.ofBijective e₀ he₀
  have hgen (i : q.2.1) : q.2.2.1 i = (e i).val.generation := (ha.1.2.2 i).symm
  refine ⟨e, fun _ => rfl, hgen, fun i => ?_⟩
  refine (ha.2 i).trans ?_
  have h := mem_removalProcessed_relabel (T := id) Function.injective_id
    (fun p r => image_id _) e (fun l : Fl a => l.val.center) (fun l => l.val.radius)
    (fun l => l.val.generation) (fun i : q.2.1 => (lab q.1 i.val a).center)
    (fun i : q.2.1 => (lab q.1 i.val a).radius) q.2.2.1 (fun _ => rfl) (fun _ => rfl) hgen k
    (closure (A a)) i
  rw [image_id] at h
  exact h

end IsotropicDrift.Construction
