/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Measurable enumeration from counts

The finite configuration charts in Section 8 can be represented
by measurable labels read from order statistics of a Borel encoding.
The labels on a chart vary with the data.
-/

public section

open MeasureTheory Set
open scoped ENat

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

private theorem finiteReal_rank_lt {s : Finset ℝ} (k : Fin s.card) (t : ℝ) :
    s.orderEmbOfFin rfl k < t ↔ (k.1 : ℕ∞) < ((s : Set ℝ) ∩ Iio t).encard := by
  let e := s.orderEmbOfFin rfl
  have he : range e = (s : Set ℝ) := s.range_orderEmbOfFin rfl
  change e k < t ↔ (k.1 : ℕ∞) < ((s : Set ℝ) ∩ Iio t).encard
  constructor
  · intro hk
    have hsub : e '' Iic k ⊆ (s : Set ℝ) ∩ Iio t := by
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨he ▸ mem_range_self i, lt_of_le_of_lt (e.monotone hi) hk⟩
    have h := encard_le_encard hsub
    rw [e.injective.encard_image, ← Finset.coe_Iic k, encard_coe_eq_coe_finsetCard,
        Fin.card_Iic] at h
    exact (by exact_mod_cast (Nat.lt_succ_self k.1) : (k.1 : ℕ∞) < (↑(k.1 + 1) : ℕ∞)).trans_le h
  · intro hk
    by_contra ht
    have hsub : (s : Set ℝ) ∩ Iio t ⊆ e '' Iio k := by
      intro x hx
      obtain ⟨i, rfl⟩ := he.symm ▸ hx.1
      refine ⟨i, ?_, rfl⟩
      exact e.lt_iff_lt.mp (lt_of_lt_of_le hx.2 (le_of_not_gt ht))
    have h := encard_le_encard hsub
    rw [e.injective.encard_image, ← Finset.coe_Iio k, encard_coe_eq_coe_finsetCard,
        Fin.card_Iio] at h
    exact (not_lt_of_ge h) hk

private theorem countImage_lt {L : Type*} (e : L → ℝ) (he : Function.Injective e)
    (s : Set L) (t : ℝ) : ((e '' s) ∩ Iio t).encard = (s ∩ e ⁻¹' Iio t).encard := by
  rw [← Set.image_inter_preimage, he.encard_image]

/-- A finite family of labels with measurable counts has a measurable
enumeration without repeated labels. Each slot has a measurable
validity test, so empty slots add no label to the family. -/
theorem exists_measurable_finite_enumeration {A L : Type*} [MeasurableSpace A] [MeasurableSpace L]
    [Nonempty L] {e : L → ℝ} (he : MeasurableEmbedding e)
    (S : A → Set L) (hS : ∀ a, (S a).Finite)
    (hcount : ∀ E : Set L, MeasurableSet E → Measurable (fun a => (S a ∩ E).encard)) :
    ∃ (B : ℕ → A → L) (active : ℕ → Set A),
      (∀ k, Measurable (B k)) ∧ (∀ k, MeasurableSet (active k)) ∧
      (∀ a, S a = {b | ∃ k, a ∈ active k ∧ B k a = b}) ∧
      (∀ a i j, a ∈ active i → a ∈ active j → B i a = B j a → i = j) := by
  classical
  let R (a : A) := ((hS a).image e).toFinset
  have hR (a : A) : (R a : Set ℝ) = e '' S a := (hS a).image e |>.coe_toFinset
  have hcard (a : A) : (↑(R a).card : ℕ∞) = (S a).encard := by
    rw [← encard_coe_eq_coe_finsetCard, hR, he.injective.encard_image]
  let active (k : ℕ) := {a | k < (R a).card}
  have hActive (k : ℕ) : MeasurableSet (active k) := by
    have h : active k = {a | (k : ℕ∞) < (S a).encard} := by
      ext a
      change k < (R a).card ↔ (k : ℕ∞) < (S a).encard
      rw [← hcard a]
      exact ENat.natCast_lt_natCast.symm
    rw [h]
    have hm := hcount univ MeasurableSet.univ
    simp only [inter_univ] at hm
    exact hm (show MeasurableSet (Ioi (k : ℕ∞)) from MeasurableSet.of_discrete)
  let key (k : ℕ) (a : active k) := (R a.1).orderEmbOfFin rfl ⟨k, a.2⟩
  have hkey (k : ℕ) : Measurable (key k) := by
    apply measurable_of_Iio
    intro t
    have hcut : Measurable (fun a : A => ((e '' S a) ∩ Iio t).encard) := by
      simp_rw [countImage_lt e he.injective]
      exact hcount _ (he.measurable measurableSet_Iio)
    have h : (key k) ⁻¹' Iio t = {a : active k | (k : ℕ∞) < ((e '' S a.1) ∩ Iio t).encard} := by
      ext a
      change (R a.1).orderEmbOfFin rfl ⟨k, a.2⟩ < t ↔
        (k : ℕ∞) < ((e '' S a.1) ∩ Iio t).encard
      rw [← hR a.1]
      exact finiteReal_rank_lt ⟨k, a.2⟩ t
    rw [h]
    exact (hcut.comp measurable_subtype_coe) (show MeasurableSet (Ioi
        (k : ℕ∞)) from MeasurableSet.of_discrete)
  have hkMem (k : ℕ) (a : active k) : key k a ∈ e '' S a.1 := by
    rw [← hR a.1]
    exact (R a.1).orderEmbOfFin_mem rfl _
  let chooseLabel (k : ℕ) (a : active k) := Function.invFun e (key k a)
  have hChoose (k : ℕ) (a : active k) : e (chooseLabel k a) = key k a :=
    Function.invFun_eq (by
      obtain ⟨b, _, hb⟩ := hkMem k a
      exact ⟨b, hb⟩)
  have hm (k : ℕ) : Measurable (chooseLabel k) :=
    he.measurable_comp_iff.mp (by simpa only [Function.comp_def, hChoose] using hkey k)
  let B (k : ℕ) (a : A) : L := if h : a ∈ active k then chooseLabel k ⟨a,
      h⟩ else Classical.choice inferInstance
  have hB (k : ℕ) : Measurable (B k) := (hm k).dite measurable_const (hActive k)
  refine ⟨B, active, hB, hActive, ?_, ?_⟩
  · intro a
    ext b
    constructor
    · intro hb
      have hh : e b ∈ (R a : Set ℝ) := by rw [hR]; exact mem_image_of_mem e hb
      obtain ⟨i, hi⟩ := (R a).range_orderEmbOfFin rfl ▸ hh
      have hact : a ∈ active i.val := i.2
      refine ⟨i.val, hact, he.injective ?_⟩
      unfold B
      rw [dite_eq_left hact, hChoose]
      exact hi
    · rintro ⟨k, hk, hbk⟩
      unfold B at hbk
      rw [dite_eq_left hk] at hbk
      obtain ⟨b', hb', he'⟩ := hkMem k ⟨a, hk⟩
      rw [← hChoose k ⟨a, hk⟩, hbk] at he'
      exact he.injective he' ▸ hb'
  · intro a i j hi hj h
    unfold B at h
    rw [dite_eq_left hi, dite_eq_left hj] at h
    have heq : key i ⟨a, hi⟩ = key j ⟨a, hj⟩ := by
      rw [← hChoose i ⟨a, hi⟩, ← hChoose j ⟨a, hj⟩, h]
    exact congrArg Fin.val (((R a).orderEmbOfFin rfl).injective heq)

variable {d : ℕ}

/-- A counting coordinate is measurable for the ball σ-algebra from
Section 8. -/
theorem measurable_ball_count {E : Set (Label d)} (hE : MeasurableSet E) :
    Measurable[ballsSigma, inferInstance] (fun Bs : Set (Label d) => (Bs ∩ E).encard) := by
  apply Measurable.of_comap_le
  unfold ballsSigma
  exact le_iSup (fun S : {S : Set (Label d) // MeasurableSet S} =>
    MeasurableSpace.comap (fun Bs : Set (Label d) => (Bs ∩ S.1).encard) inferInstance) ⟨E, hE⟩

/-- The label encoding is a measurable embedding in the real line. -/
theorem exists_label_real_encoding (d : ℕ) :
    ∃ e : Label d → ℝ, MeasurableEmbedding e := by
  let t (β : Label d) : Vec d × ℝ × ℕ := β.toTuple
  have ht : Function.Bijective t := by
    constructor
    · rintro ⟨x, r, k⟩ ⟨y, s, j⟩ h
      cases h
      rfl
    · rintro ⟨x, r, k⟩
      exact ⟨⟨x, r, k⟩, rfl⟩
  let a := Equiv.ofBijective t ht
  have ha : MeasurableEmbedding t := by
    change MeasurableEmbedding (a : Label d → Vec d × ℝ × ℕ)
    apply MeasurableEquiv.measurableEmbedding
      (⟨a, Measurable.of_comap_le le_rfl, ?_⟩ : Label d ≃ᵐ (Vec d × ℝ × ℕ))
    apply Measurable.of_comap_le
    change (MeasurableSpace.comap t inferInstance).comap (a.symm : _ → Label d) ≤ _
    rw [MeasurableSpace.comap_comp]
    have h : t ∘ a.symm = id := funext a.apply_symm_apply
    rw [h, MeasurableSpace.comap_id]
  exact ⟨embeddingReal _ ∘ t, (measurableEmbedding_embeddingReal _).comp ha⟩

end IsotropicDrift.Foundations.SweepCore
