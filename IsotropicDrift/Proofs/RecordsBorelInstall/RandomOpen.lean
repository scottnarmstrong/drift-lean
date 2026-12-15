/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Field
public import IsotropicDrift.Foundations.MeasFields.Boxes

/-!
# Jointly measurable versions on a random open set (Section 13, Section 8)

A field `F ω` which is only locally integrable on an open set `A ω` depending on the parameter (the
output `Θ` of `p.sweep` on `B_ρ(x₀)`) has a jointly measurable version `G` with `G (ω, ·) = F ω`
almost everywhere on `A ω`, as soon as

* for every rational box `R` the event `R ⊆ A ω` is measurable, and
* the integral over `R`, set to zero when `R ⊄ A ω`, is a measurable function of `ω`.

The version is glued from the versions of the fields `1_{R_n ⊆ A ω} 1_{R_n} F ω` (rational box
criterion) along the first rational box containing the point and contained in `A ω`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.RecordsBorelInstall

open IsotropicDrift.Foundations.MeasFields

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

open scoped Classical in
/-- **A jointly measurable version of a field on a random open set.** -/
theorem exists_measurable_version_random_open (A : Ω → Set (PDE.Vec d))
    (hA : ∀ ω, IsOpen (A ω)) (hbox : ∀ a b : Fin d → ℚ, MeasurableSet {ω | ratBox a b ⊆ A ω})
    (F : Ω → PDE.Vec d → ℝ) (hF : ∀ ω, LocallyIntegrableOn (F ω) (A ω))
    (hint : ∀ a b : Fin d → ℚ, Measurable fun ω =>
      if ratBox a b ⊆ A ω then ∫ x in ratBox a b, F ω x else 0) :
    ∃ G : Ω × PDE.Vec d → ℝ, Measurable G ∧ ∀ ω, ∀ᵐ x ∂(volume.restrict (A ω)), G (ω, x) = F ω x := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ((Fin d → ℚ) × (Fin d → ℚ))
  let Q : ℕ → Set (PDE.Vec d) := fun n => ratBox (e n).1 (e n).2
  let E : ℕ → Set Ω := fun n => {ω | Q n ⊆ A ω}
  have hE : ∀ n, MeasurableSet (E n) := fun n => hbox _ _
  let Fn : ℕ → Ω → PDE.Vec d → ℝ := fun n ω => if ω ∈ E n then (Q n).indicator (F ω) else 0
  have hFn : ∀ n, MeasField (Fn n) := by
    intro n
    refine measField_of_ratBox (fun ω => ?_) fun a b => ?_
    · by_cases hω : ω ∈ E n
      · simp only [Fn, hω, ite_true]
        exact (((hF ω).integrableOn_compact_subset hω (isCompact_ratBox _ _)).integrable_indicator
          (measurableSet_ratBox _ _)).locallyIntegrable
      · simp only [Fn, hω, ite_false]
        exact locallyIntegrable_zero
    · have heq : (fun ω => ∫ x in ratBox a b, Fn n ω x) = fun ω =>
          if ω ∈ E n then
            (if ratBox (a ⊔ (e n).1) (b ⊓ (e n).2) ⊆ A ω then
              ∫ x in ratBox (a ⊔ (e n).1) (b ⊓ (e n).2), F ω x else 0) else 0 := by
        funext ω
        by_cases hω : ω ∈ E n
        · have hsub : ratBox (a ⊔ (e n).1) (b ⊓ (e n).2) ⊆ A ω := by
            rw [← ratBox_inter]
            exact inter_subset_right.trans hω
          simp only [Fn, hω, ite_true, hsub]
          rw [setIntegral_indicator (measurableSet_ratBox _ _), ratBox_inter]
        · simp only [Fn, hω, ite_false, Pi.zero_apply, integral_zero]
      rw [heq]
      exact Measurable.ite (hE n) (hint _ _) measurable_const
  choose G hGm hGF using fun n => (hFn n).hasMeasVersion
  let P : ℕ → Set (Ω × PDE.Vec d) := fun n => {q | q.2 ∈ Q n ∧ q.1 ∈ E n}
  have hP : ∀ n, MeasurableSet (P n) := fun n =>
    (measurable_snd (measurableSet_ratBox _ _)).inter (measurable_fst (hE n))
  have hex : ∀ q : Ω × PDE.Vec d, ∃ n, q ∈ P n ∨ (n = 0 ∧ q ∉ ⋃ m, P m) := by
    intro q
    by_cases hq : q ∈ ⋃ m, P m
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hq
      exact ⟨m, Or.inl hm⟩
    · exact ⟨0, Or.inr ⟨rfl, hq⟩⟩
  have hmeas : ∀ n, MeasurableSet {q | q ∈ P n ∨ (n = 0 ∧ q ∉ ⋃ m, P m)} := by
    intro n
    by_cases hn : n = 0
    · simp only [hn, true_and]
      exact (hP 0).union (MeasurableSet.iUnion hP).compl
    · simp only [hn, false_and, or_false]
      exact hP n
  have hidx : Measurable fun q => Nat.find (hex q) := measurable_find hex hmeas
  have hglue : Measurable fun r : ℕ × (Ω × PDE.Vec d) => G r.1 r.2 :=
    measurable_from_prod_countable_right fun n => hGm n
  refine ⟨fun q => G (Nat.find (hex q)) q, hglue.comp (hidx.prodMk measurable_id), fun ω => ?_⟩
  have hall : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ n, ω ∈ E n → x ∈ Q n →
      G n (ω, x) = F ω x := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [hGF n ω] with x hx hω hxQ
    rw [hx]
    simp only [Fn, hω, ite_true, indicator_of_mem hxQ]
  refine (ae_restrict_iff' (hA ω).measurableSet).2 ?_
  filter_upwards [hall] with x hx hxA
  obtain ⟨a, b, hmem, hsub⟩ := exists_ratBox_mem_subset (hA ω) hxA
  obtain ⟨n, hn⟩ := he (a, b)
  have hQn : Q n = ratBox a b := by simp only [Q, hn]
  have hq : (ω, x) ∈ P n := by
    refine ⟨?_, ?_⟩
    · change x ∈ Q n
      rw [hQn]
      exact ⟨fun i => (hmem i).1.le, fun i => (hmem i).2.le⟩
    · change Q n ⊆ A ω
      rw [hQn]
      exact hsub
  have hspec := Nat.find_spec (hex (ω, x))
  rcases hspec with hm | ⟨-, hnot⟩
  · exact hx _ hm.2 hm.1
  · exact absurd (mem_iUnion.2 ⟨n, hq⟩) hnot

end IsotropicDrift.Proofs.RecordsBorelInstall

end
