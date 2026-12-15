/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Basic
public import PDEFoundation.Sobolev.Mean
public import Mathlib.Topology.Algebra.Support
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Sampling balls and their flattening weights

The sampling data and scalar formulas of Lemma l.flattening,
Section 8.
-/

public section

open Function MeasureTheory Set PDE
open scoped BigOperators

namespace IsotropicDrift.Foundations.Flattening

/-- The finite family of sampling balls and cutoffs on an open domain.
The Lipschitz bound uses Euclidean distance on the native vector carrier. -/
structure SamplingFamily (d : ℕ) (ι : Type*) (Ω : Set (Vec d)) (C₁ : ℝ) where
  center : ι → Vec d
  radius : ι → ℝ
  generation : ι → ℕ
  cutoff : ι → Vec d → ℝ
  core : ι → Set (Vec d)
  radius_pos : ∀ i, 0 < radius i
  closure_subset : ∀ i, closure (euclideanBall (center i) (radius i)) ⊆ Ω
  disjoint_same : ∀ ⦃i j⦄, i ≠ j → generation i = generation j →
    Disjoint (euclideanBall (center i) (radius i)) (euclideanBall (center j) (radius j))
  cutoff_nonneg : ∀ i x, 0 ≤ cutoff i x
  cutoff_le_one : ∀ i x, cutoff i x ≤ 1
  support_subset : ∀ i, tsupport (cutoff i) ⊆ euclideanBall (center i) (radius i)
  compact_support : ∀ i, HasCompactSupport (cutoff i)
  core_measurable : ∀ i, MeasurableSet (core i)
  core_subset : ∀ i, core i ⊆ euclideanBall (center i) (radius i)
  cutoff_eq_one : ∀ i x, x ∈ core i → cutoff i x = 1
  cutoff_lipschitz : ∀ i x y, |cutoff i x - cutoff i y| ≤
    C₁ / radius i * vecEuclideanNorm (x - y)
  cutoff_const : ∀ ⦃i j⦄, generation j < generation i → ∃ a : ℝ,
    ∀ x ∈ euclideanBall (center j) (radius j), cutoff i x = a

namespace SamplingFamily

variable {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} {C₁ : ℝ}

/-- The open round sampling ball of one label. -/
@[expose] def ball (A : SamplingFamily d ι Ω C₁) (i : ι) : Set (Vec d) :=
  euclideanBall (A.center i) (A.radius i)

/-- The union of the prescribed cores. -/
@[expose] def coreUnion (A : SamplingFamily d ι Ω C₁) : Set (Vec d) :=
  ⋃ i, A.core i

variable [Fintype ι] (A : SamplingFamily d ι Ω C₁)

/-- The weight of the original value in the flattened function. -/
@[expose] noncomputable def pi (x : Vec d) : ℝ :=
  ∏ i, (1 - A.cutoff i x)

/-- The weight of a ball average in the flattened function. -/
@[expose] noncomputable def weight (i : ι) (x : Vec d) : ℝ :=
  A.cutoff i x * ∏ j ∈ Finset.univ.filter (fun j => A.generation i < A.generation j),
    (1 - A.cutoff j x)

/-- The radius-weighted sum appearing in the current estimate. -/
@[expose] noncomputable def radiusWeight (x : Vec d) : ℝ :=
  ∑ i, A.radius i * A.weight i x

/-- The flattened scalar function, using the literal mean on each ball. -/
@[expose] noncomputable def flat (v : Vec d → ℝ) (x : Vec d) : ℝ :=
  A.pi x * v x + ∑ i, A.weight i x * integralAverage (A.ball i) v

omit [Fintype ι] in
theorem cutoff_eq_zero_of_not_mem_ball {i : ι} {x : Vec d} (hx : x ∉ A.ball i) :
    A.cutoff i x = 0 := by
  by_contra h
  exact hx (A.support_subset i (subset_tsupport _ h))

theorem weight_eq_zero_of_cutoff_eq_zero {i : ι} {x : Vec d} (hx : A.cutoff i x = 0) :
    A.weight i x = 0 := by
  rw [weight, hx, zero_mul]

theorem weight_nonneg (i : ι) (x : Vec d) : 0 ≤ A.weight i x :=
  mul_nonneg (A.cutoff_nonneg i x) (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (A.cutoff_le_one j x))

theorem pi_nonneg (x : Vec d) : 0 ≤ A.pi x :=
  Finset.prod_nonneg fun i _ => sub_nonneg.mpr (A.cutoff_le_one i x)

theorem pi_eq_zero_on_core {i : ι} {x : Vec d} (hx : x ∈ A.core i) : A.pi x = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [A.cutoff_eq_one i x hx, sub_self]

omit [Fintype ι] in
private theorem partition_on (gen : ι → ℕ) (z : ι → ℝ) (S : Finset ι)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, gen i = gen j → i = j) :
    (∏ i ∈ S, (1 - z i)) +
      ∑ i ∈ S, z i * ∏ j ∈ S.filter (fun j => gen i < gen j), (1 - z j) = 1 := by
  classical
  induction S using Finset.induction_on_max_value gen with
  | empty => simp
  | insert a S ha hmax ih =>
    have hlt (i : ι) (hi : i ∈ S) : gen i < gen a :=
      lt_of_le_of_ne (hmax i hi) fun he =>
        ha ((hinj i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a S) he) ▸ hi)
    have hfilter : (insert a S).filter (fun j => gen a < gen j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi, h⟩ := Finset.mem_filter.mp hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (lt_irrefl _) h
      · exact (not_lt_of_ge (hmax i hi)) h
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hfilter, Finset.prod_empty, mul_one]
    have hfactor :
        (∑ i ∈ S, z i * ∏ j ∈ (insert a S).filter (fun j => gen i < gen j), (1 - z j)) =
          (1 - z a) * ∑ i ∈ S, z i * ∏ j ∈ S.filter (fun j => gen i < gen j), (1 - z j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hfilters : (insert a S).filter (fun j => gen i < gen j) =
          insert a (S.filter (fun j => gen i < gen j)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hj, hh⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hj, hh⟩
        · rintro (rfl | ⟨hj, hh⟩)
          · exact ⟨Or.inl rfl, hlt i hi⟩
          · exact ⟨Or.inr hj, hh⟩
      rw [hfilters, Finset.prod_insert (fun hh => ha (Finset.mem_filter.mp hh).1)]
      ring
    rw [hfactor]
    have hprevious := ih fun i hi j hj => hinj i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj)
    linear_combination (1 - z a) * hprevious

/-- The original value and the ball averages have total weight one. -/
theorem pi_add_sum_weight (x : Vec d) : A.pi x + ∑ i, A.weight i x = 1 := by
  classical
  let S := Finset.univ.filter (fun i => A.cutoff i x ≠ 0)
  have hS (i : ι) : i ∈ S ↔ A.cutoff i x ≠ 0 := by simp [S]
  have hinj (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S)
      (he : A.generation i = A.generation j) : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (A.disjoint_same hne he)
      (A.support_subset i (subset_tsupport _ ((hS i).mp hi)))
      (A.support_subset j (subset_tsupport _ ((hS j).mp hj)))
  have hprod : (∏ i ∈ S, (1 - A.cutoff i x)) = A.pi x := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [not_not.mp (mt (hS i).mpr hi), sub_zero]
  have hw (i : ι) :
      A.weight i x = A.cutoff i x * ∏ j ∈ S.filter (fun j => A.generation i < A.generation j),
        (1 - A.cutoff j x) := by
    rw [weight]
    congr 1
    symm
    apply Finset.prod_subset
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j hj hj'
      have hjS : j ∉ S := fun h => hj' (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hj).2⟩)
      rw [not_not.mp (mt (hS j).mpr hjS), sub_zero]
  rw [← Finset.sum_subset (Finset.subset_univ S)
    (fun i _ hi => A.weight_eq_zero_of_cutoff_eq_zero (not_not.mp (mt (hS i).mpr hi)))]
  rw [← hprod]
  simp_rw [hw]
  exact partition_on A.generation (fun i => A.cutoff i x) S hinj

/-- Outside the cutoff supports, flattening preserves the original value. -/
theorem flat_eq_of_cutoffs_eq_zero {v : Vec d → ℝ} {x : Vec d}
    (h : ∀ i, A.cutoff i x = 0) : A.flat v x = v x := by
  simp [flat, pi, weight, h]

/-- Flattening gives a constant value on each core, even for arbitrary representatives. -/
theorem flat_constant_on_core (v : Vec d → ℝ) (i : ι) :
    ∃ a : ℝ, ∀ x ∈ A.core i, A.flat v x = a := by
  by_cases h : (A.core i).Nonempty
  · obtain ⟨y, hy⟩ := h
    refine ⟨A.flat v y, fun x hx => ?_⟩
    rw [flat, flat, A.pi_eq_zero_on_core hx, A.pi_eq_zero_on_core hy, zero_mul, zero_mul,
      zero_add, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    by_cases hj : A.generation j < A.generation i
    · have hz (u : Vec d) (hu : u ∈ A.core i) : A.weight j u = 0 := by
        have hm : i ∈ Finset.univ.filter (fun l => A.generation j < A.generation l) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩
        have hz : 1 - A.cutoff i u = 0 := by rw [A.cutoff_eq_one i u hu, sub_self]
        rw [weight, Finset.prod_eq_zero hm hz, mul_zero]
      rw [hz x hx, hz y hy]
    · have heq (l : ι) (hl : A.generation j < A.generation l) :
          A.cutoff l x = A.cutoff l y := by
        obtain ⟨a, ha⟩ := A.cutoff_const (lt_of_le_of_lt (Nat.le_of_not_lt hj) hl)
        exact (ha x (A.core_subset i hx)).trans (ha y (A.core_subset i hy)).symm
      have hcutoff : A.cutoff j x = A.cutoff j y := by
        rcases (Nat.le_of_not_lt hj).lt_or_eq with hlt | hgen
        · obtain ⟨a, ha⟩ := A.cutoff_const hlt
          exact (ha x (A.core_subset i hx)).trans (ha y (A.core_subset i hy)).symm
        · by_cases hij : i = j
          · subst j
            rw [A.cutoff_eq_one i x hx, A.cutoff_eq_one i y hy]
          · have hz (u : Vec d) (hu : u ∈ A.core i) : A.cutoff j u = 0 :=
              A.cutoff_eq_zero_of_not_mem_ball fun hu' =>
                Set.disjoint_left.mp (A.disjoint_same hij hgen) (A.core_subset i hu) hu'
            rw [hz x hx, hz y hy]
      rw [weight, weight, hcutoff]
      congr 1
      exact Finset.prod_congr rfl fun l hl => congrArg (1 - ·) (heq l (Finset.mem_filter.mp hl).2)
  · exact ⟨0, fun x hx => (h ⟨x, hx⟩).elim⟩

end SamplingFamily

end IsotropicDrift.Foundations.Flattening
