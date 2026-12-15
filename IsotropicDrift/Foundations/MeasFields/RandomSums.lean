/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Sums and products over random finite index sets

The constructions sum corrections over a finite family chosen by the parameter (selected holes,
active records).  Over a countable index type with measurable membership events, the `finsum`
and `finprod` of fields with measurable versions have measurable versions.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace IsotropicDrift.Foundations.MeasFields.HasMeasVersion

variable {Ω α ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Countable ι]
  {μ : Measure α} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

omit [Countable ι] in
/-- A field restricted to the event `i ∈ S ω`. -/
theorem ite_mem {S : Ω → Set ι} {i : ι} (hS : MeasurableSet {ω | i ∈ S ω}) {β : Type*}
    [MeasurableSpace β] {F H : Ω → α → β} [∀ ω, Decidable (i ∈ S ω)]
    (hF : HasMeasVersion μ F) (hH : HasMeasVersion μ H) :
    HasMeasVersion μ (fun ω x => if i ∈ S ω then F ω x else H ω x) :=
  hF.piecewise hH (A := fun ω => {_x | i ∈ S ω}) (measurable_fst hS)

/-- Sums over a random finite set of indices. -/
theorem finsum_mem_random {S : Ω → Set ι} (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hfin : ∀ ω, (S ω).Finite) {F : ι → Ω → α → E} (hF : ∀ i, HasMeasVersion μ (F i)) :
    HasMeasVersion μ (fun ω x => ∑ᶠ i ∈ S ω, F i ω x) := by
  classical
  have h : HasMeasVersion μ (fun ω x => ∑' i, if i ∈ S ω then F i ω x else 0) :=
    tsum fun i => ite_mem (hS i) (hF i) (of_measurable measurable_const)
  refine h.congr fun ω => Eventually.of_forall fun x => ?_
  have hsum : ∑' i, (if i ∈ S ω then F i ω x else 0) =
      ∑ i ∈ (hfin ω).toFinset, F i ω x := by
    rw [tsum_eq_sum (s := (hfin ω).toFinset)]
    · exact Finset.sum_congr rfl fun i hi => ite_eq_left ((hfin ω).mem_toFinset.1 hi)
    · intro i hi
      exact ite_eq_right fun h => hi ((hfin ω).mem_toFinset.2 h)
  change (∑' i, if i ∈ S ω then F i ω x else 0) = ∑ᶠ i ∈ S ω, F i ω x
  rw [hsum, finsum_mem_eq_finite_toFinset_sum _ (hfin ω)]

/-- Real products over a random finite set of indices. -/
theorem finprod_mem_random {S : Ω → Set ι} (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hfin : ∀ ω, (S ω).Finite) {F : ι → Ω → α → ℝ} (hF : ∀ i, HasMeasVersion μ (F i)) :
    HasMeasVersion μ (fun ω x => ∏ᶠ i ∈ S ω, F i ω x) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : ℕ → Finset ι, Function.Surjective e := exists_surjective_nat _
  have hex : ∀ ω, ∃ n, (e n : Set ι) = S ω := by
    intro ω
    obtain ⟨n, hn⟩ := he (hfin ω).toFinset
    exact ⟨n, by rw [hn, (hfin ω).coe_toFinset]⟩
  have hset : ∀ n, MeasurableSet {ω | (e n : Set ι) = S ω} := by
    intro n
    have : {ω | (e n : Set ι) = S ω} =
        ⋂ i, {ω | i ∈ S ω ↔ i ∈ e n} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, Set.ext_iff, SetLike.mem_coe]
      exact forall_congr' fun i => Iff.comm
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : i ∈ e n
    · simp only [hi, iff_true]
      exact hS i
    · simp only [hi, iff_false]
      exact (hS i).compl
  have h : ∀ n, HasMeasVersion μ (fun ω x => ∏ i ∈ e n, F i ω x) := by
    intro n
    have hp := comp_pi (ι := e n) (F := fun i => F i) (fun i => hF i)
      (φ := fun v => ∏ i, v i) (Finset.measurable_prod _ fun i _ => measurable_pi_apply i)
    refine hp.congr fun ω => Eventually.of_forall fun x => ?_
    exact Finset.prod_coe_sort (e n) fun i => F i ω x
  have hsel := select (H := fun n ω x => ∏ i ∈ e n, F i ω x) h
    (k := fun ω => Nat.find (hex ω)) (measurable_find hex hset)
  refine hsel.congr fun ω => Eventually.of_forall fun x => ?_
  have hspec := Nat.find_spec (hex ω)
  change ∏ i ∈ e (Nat.find (hex ω)), F i ω x = ∏ᶠ i ∈ S ω, F i ω x
  exact (finprod_mem_coe_finset (fun i => F i ω x) _).symm.trans
    (finprod_mem_congr hspec fun _ _ => rfl)

end IsotropicDrift.Foundations.MeasFields.HasMeasVersion
