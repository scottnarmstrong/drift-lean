/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Sums and products over a countable index type are measurable

For measurable `f i : X → M`, `i` in a countable type, the `finsum` and `finprod` over *all*
indices are measurable, with no finiteness assumption: on the (measurable) event that the support
is finite the value is a finite sum selected among countably many, and elsewhere it is the junk
value `0` (resp. `1`).  This is how the sums over lattice points and over random locally finite
sets of balls in `d.update` are measurable (Section 11).
-/

public section

open Set Function MeasureTheory

namespace IsotropicDrift.Proofs.UpdateMeasGeometry

variable {ι X M : Type*} [Countable ι] [MeasurableSpace X] [CommMonoid M] [MeasurableSpace M]
  [MeasurableMul₂ M] [MeasurableSingletonClass M]

/-- A product over all indices of a countable type is measurable. -/
@[to_additive
  /-- A sum over all indices of a countable type is measurable. -/]
theorem measurable_finprod_countable (f : ι → X → M) (hf : ∀ i, Measurable (f i)) :
    Measurable fun x => ∏ᶠ i, f i x := by
  classical
  obtain ⟨e, he⟩ : ∃ e : ℕ → Finset ι, Surjective e := exists_surjective_nat _
  let Q : ℕ → X → Prop := fun n x => ∀ i, i ∉ e n → f i x = 1
  have hQ : ∀ n, MeasurableSet {x | Q n x} := by
    intro n
    have : {x | Q n x} = ⋂ i, ⋂ (_ : i ∉ e n), f i ⁻¹' {1} := by
      ext x
      simp only [Q, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      hf i (measurableSet_singleton 1)
  have hsub : ∀ n x, Q n x → mulSupport (fun i => f i x) ⊆ e n := by
    intro n x h i hi
    by_contra hne
    exact hi (h i (by simpa only [SetLike.mem_coe] using hne))
  -- the selection function: `0` codes an infinite support, `n + 1` the first finite cover
  have hex : ∀ x, ∃ k : ℕ, (∃ n, k = n + 1 ∧ Q n x) ∨ (k = 0 ∧ ∀ n, ¬ Q n x) := by
    intro x
    by_cases h : ∃ n, Q n x
    · obtain ⟨n, hn⟩ := h
      exact ⟨n + 1, Or.inl ⟨n, rfl, hn⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, fun n hn => h ⟨n, hn⟩⟩⟩
  let g : ℕ → X → M := fun k x => Nat.casesOn k 1 fun n => ∏ i ∈ e n, f i x
  have hg : ∀ k, Measurable (g k) := by
    intro k
    cases k with
    | zero => exact measurable_const
    | succ n => exact Finset.measurable_fun_prod (e n) fun i _ => hf i
  have hp : ∀ k, MeasurableSet {x | (∃ n, k = n + 1 ∧ Q n x) ∨ (k = 0 ∧ ∀ n, ¬ Q n x)} := by
    intro k
    have : {x | (∃ n, k = n + 1 ∧ Q n x) ∨ (k = 0 ∧ ∀ n, ¬ Q n x)} =
        (⋃ n, ⋃ (_ : k = n + 1), {x | Q n x}) ∪
          ⋃ (_ : k = 0), ⋂ n, {x | Q n x}ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_iInter, mem_compl_iff, exists_prop]
    rw [this]
    exact (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hQ n).union
      (MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n => (hQ n).compl)
  have hk := measurable_find hex hp
  have hmeas : Measurable fun x => g (Nat.find (hex x)) x :=
    (measurable_from_prod_countable_right (f := fun q : ℕ × X => g q.1 q.2) hg).comp
      (hk.prodMk measurable_id)
  convert hmeas using 1
  funext x
  rcases Nat.find_spec (hex x) with ⟨n, hn, hQn⟩ | ⟨h0, hnone⟩
  · rw [hn]
    exact finprod_eq_prod_of_mulSupport_subset _ (hsub n x hQn)
  · rw [h0]
    refine finprod_of_infinite_mulSupport fun hfin => ?_
    obtain ⟨n, hn⟩ := he hfin.toFinset
    refine hnone n fun i hi => ?_
    by_contra hne
    exact hi (hn ▸ hfin.mem_toFinset.2 hne)

end IsotropicDrift.Proofs.UpdateMeasGeometry

end
