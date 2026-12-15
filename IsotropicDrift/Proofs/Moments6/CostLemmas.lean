/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Elementary sums for the cost (Section 14)

* `sum_biUnion_le_of_nonneg`: a nonnegative sum over a union is at most the sum of the sums;
* `sum_image_le_of_nonneg`: a nonnegative sum over an image is at most the sum over the domain;
* `sum_card_le_mul_of_incidence`: `∑_{u ∈ Q} |M u| ≤ K |B|` if `M u ⊆ B` and each `v ∈ B` lies in
  at most `K` of the sets `M u` (Section 14, `∑_{U ∈ 𝒬_{h+1}} m(U) ≤ 5^d B_h`).
-/

public section

open Finset

namespace IsotropicDrift.Proofs.Moments6

theorem sum_biUnion_le_of_nonneg {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : ι → Finset κ)
    (g : κ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ i ∈ s, ∑ x ∈ t i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
    have hi : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, g x := Finset.sum_nonneg fun x _ => hg x
    linarith only [h, hi, ih]

theorem sum_image_le_of_nonneg {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (f : ι → κ)
    (g : κ → ℝ) (hg : ∀ x, 0 ≤ g x) : ∑ x ∈ s.image f, g x ≤ ∑ i ∈ s, g (f i) := by
  classical
  have : s.image f = s.biUnion fun i => {f i} := by
    ext x; simp [eq_comm]
  rw [this]
  refine (sum_biUnion_le_of_nonneg s (fun i => {f i}) g hg).trans (le_of_eq ?_)
  simp

theorem sum_card_le_mul_of_incidence {U V : Type*} [DecidableEq U] [DecidableEq V]
    (Q : Finset U) (B : Finset V) (M : U → Finset V) (K : ℕ)
    (hM : ∀ u ∈ Q, M u ⊆ B) (hK : ∀ v ∈ B, (Q.filter fun u => v ∈ M u).card ≤ K) :
    ∑ u ∈ Q, (M u).card ≤ K * B.card := by
  classical
  calc
    _ = ∑ u ∈ Q, ∑ v ∈ B, if v ∈ M u then 1 else 0 := by
      apply sum_congr rfl
      intro u hu
      rw [← sum_filter]
      have he : B.filter (fun v => v ∈ M u) = M u := by
        ext v
        exact mem_filter.trans ⟨And.right, fun hv => ⟨hM u hu hv, hv⟩⟩
      rw [he]
      simp
    _ = ∑ v ∈ B, (Q.filter fun u => v ∈ M u).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v hv
      rw [← sum_filter]
      simp
    _ ≤ ∑ _v ∈ B, K := sum_le_sum hK
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

end IsotropicDrift.Proofs.Moments6

end
