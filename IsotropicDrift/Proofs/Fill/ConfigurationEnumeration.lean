/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Construction.Configurations
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Order.Interval.Finset.Fin

/-!
# Measurable enumeration of a finite label configuration

A Borel real code orders the labels. Comparing an order statistic
with a threshold only counts configuration points in one Borel set.
-/

public section

open Set MeasureTheory

namespace IsotropicDrift.Construction

/-- Labels have a measurable embedding into the real line. -/
theorem exists_fillLabel_real_embedding (d : ℕ) :
    ∃ e : Label d → ℝ, MeasurableEmbedding e := by
  let e : Label d ≃ᵐ PDE.Vec d × ℝ × ℕ := {
    toEquiv := ⟨Label.toTuple, fun t => ⟨t.1, t.2.1, t.2.2⟩,
      by rintro ⟨x, r, k⟩; rfl, by rintro ⟨x, r, k⟩; rfl⟩
    measurable_toFun := Measurable.of_comap_le le_rfl
    measurable_invFun := by
      apply Measurable.of_comap_le
      change (MeasurableSpace.comap Label.toTuple inferInstance).comap _ ≤ _
      rw [MeasurableSpace.comap_comp]
      exact measurable_id.comap_le }
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real (α := PDE.Vec d × ℝ × ℕ)
  exact ⟨f ∘ e, hf.comp e.measurableEmbedding⟩

private theorem meas_count_config {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {F : X → Set Z} (hF : Measurable[_, configSigma _] F)
    {A : Set Z} (hA : MeasurableSet A) :
    Measurable (fun x => (F x ∩ A).encard) := by
  have hc : @Measurable (Set Z) ℕ∞ (configSigma _) _ (fun S => (S ∩ A).encard) :=
    Measurable.of_comap_le (le_iSup_of_le A (le_iSup_of_le hA le_rfl))
  exact hc.comp hF

/-- A fixed-cardinality family of configurations in a measurably coded
space has measurable coordinate functions listing its distinct points. -/
theorem exists_measurable_config_enum {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (e : Z → ℝ) (he : MeasurableEmbedding e)
    (F : X → Set Z) (hF : Measurable[_, configSigma _] F)
    (N : ℕ) (hN : ∀ x, (F x).encard = N) :
    ∃ a : X → Fin N → Z,
      (∀ i, Measurable (fun x => a x i)) ∧ ∀ x, Function.Injective (a x) ∧ range (a x) = F x := by
  classical
  have hFin (x : X) : (e '' F x).Finite := finite_of_encard_eq_coe
    ((he.injective.encard_image _).trans (hN x))
  let s := fun x => (hFin x).toFinset
  have hs (x : X) : (s x).card = N := by
    exact_mod_cast ((hFin x).encard_eq_coe_toFinset_card.symm).trans
      ((he.injective.encard_image _).trans (hN x))
  let b := fun x => (s x).orderEmbOfFin (hs x)
  have hRange (x : X) : range (b x) = e '' F x := by
    rw [Finset.range_orderEmbOfFin, Finite.coe_toFinset]
  have hb (x : X) (i : Fin N) : ∃ t ∈ F x, e t = b x i := by
    change b x i ∈ e '' F x
    rw [← hRange]
    exact mem_range_self i
  choose a ha heq using hb
  have hM (i : Fin N) : Measurable (fun x => b x i) := by
    apply measurable_of_Iio
    intro r
    have hc := meas_count_config hF (he.measurable measurableSet_Iio :
      MeasurableSet (e ⁻¹' Iio r))
    have hset : (fun x => b x i) ⁻¹' Iio r =
        (fun x => (F x ∩ e ⁻¹' Iio r).encard) ⁻¹' Ioi (i.val : ℕ∞) := by
      ext x
      have hImage : e '' (F x ∩ e ⁻¹' Iio r) = (b x) '' {j | b x j < r} := by
        ext t
        constructor
        · rintro ⟨u, ⟨hu, hr⟩, rfl⟩
          have ht : e u ∈ range (b x) := (hRange x).symm ▸ mem_image_of_mem e hu
          obtain ⟨j, hj⟩ := ht
          exact ⟨j, by change b x j < r; rwa [hj], hj⟩
        · rintro ⟨j, hr, rfl⟩
          exact ⟨a x j, ⟨ha x j, by change e (a x j) < r; rwa [heq]⟩, heq x j⟩
      have hCount : (F x ∩ e ⁻¹' Iio r).encard = {j | b x j < r}.encard := by
        rw [← he.injective.encard_image, hImage, (b x).injective.encard_image]
      change b x i < r ↔ (i.val : ℕ∞) < (F x ∩ e ⁻¹' Iio r).encard
      rw [hCount]
      constructor
      · intro hi
        have hI : Iic i ⊆ {j | b x j < r} := fun j hj => ((b x).monotone hj).trans_lt hi
        have hc' := encard_mono hI
        rw [← Finset.coe_Iic, encard_coe_eq_coe_finsetCard, Fin.card_Iic] at hc'
        exact (by exact_mod_cast Nat.lt_succ_self i.val : (i.val : ℕ∞) < ↑(i.val + 1)).trans_le hc'
      · intro hi
        by_contra hn
        have hI : {j | b x j < r} ⊆ Iio i := by
          intro j hj
          by_contra hj'
          exact hn (((b x).monotone (le_of_not_gt hj')).trans_lt hj)
        have hc' := encard_mono hI
        rw [← Finset.coe_Iio, encard_coe_eq_coe_finsetCard, Fin.card_Iio] at hc'
        exact (not_lt_of_ge hc') hi
    rw [hset]
    exact hc (Set.to_countable _).measurableSet
  refine ⟨a, ?_, ?_⟩
  · intro i
    apply he.measurable_comp_iff.mp
    simpa only [Function.comp_def, heq] using hM i
  · intro x
    refine ⟨fun i j h => (b x).injective ((heq x i).symm.trans ((congrArg e h).trans (heq x j))),
      Subset.antisymm (range_subset_iff.mpr (ha x)) ?_⟩
    intro u hu
    have hmem : e u ∈ range (b x) := (hRange x).symm ▸ mem_image_of_mem e hu
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, he.injective ((heq x i).trans hi)⟩

end IsotropicDrift.Construction

end
