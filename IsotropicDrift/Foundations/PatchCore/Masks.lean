/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.Cutoff
import IsotropicDrift.Foundations.PatchCore.WeightIdentities
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Reduction of the cutoff masks

The higher-generation factors are constant on the lower-generation
supports, giving the derivative and value formulas in Section 11.
-/

public section

open Set
open scoped Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ} {p : ConstructionParams d} {H : Set (Label d)}
  {I : Set (Hole d)}

/-- In the weight of Section 11, the product over higher generations
can be evaluated at the lower root. This is the constancy used at Section 11. -/
theorem patch_generation_weight_eq_mul_cutoff (i : Hole d)
    (hconst : ∀ j ∈ I, holeGen p H i < holeGen p H j →
      EqOn (holeCutoff p H j) (fun _ => holeCutoff p H j i.rootCenter)
        (tsupport (holeCutoff p H i))) (x : Vec d) :
    (holeCutoff p H i x *
      ∏ᶠ (j ∈ I) (_ : holeGen p H i < holeGen p H j), (1 - holeCutoff p H j x)) =
    (∏ᶠ (j ∈ I) (_ : holeGen p H i < holeGen p H j), (1 - holeCutoff p H j i.rootCenter)) *
      holeCutoff p H i x := by
  by_cases hx : x ∈ tsupport (holeCutoff p H i)
  · rw [mul_comm (holeCutoff p H i x)]
    congr 1
    apply finprod_mem_congr rfl
    intro j hj
    apply finprod_congr
    intro hgen
    exact congrArg (1 - ·) (hconst j hj hgen hx)
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero]

/-- The factor multiplying the individual cutoff in Section 11
lies in `[0,1]`, so each lower cutoff keeps its original Lipschitz bound. -/
theorem patch_generation_weight_factor_bounds (hI : I.Finite) (i : Hole d) :
    let b := ∏ᶠ (j ∈ I) (_ : holeGen p H i < holeGen p H j),
      (1 - holeCutoff p H j i.rootCenter)
    0 ≤ b ∧ b ≤ 1 := by
  classical
  dsimp only
  rw [finprod_mem_eq_finite_toFinset_prod _ hI]
  simp only [finprod_eq_if]
  rw [← Finset.prod_filter]
  exact ⟨Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr (holeCutoff_nonneg_le_one _).2),
    Finset.prod_le_one₀ (fun _ _ => sub_nonneg.mpr (holeCutoff_nonneg_le_one _).2)
      (fun _ _ => sub_le_self _ (holeCutoff_nonneg_le_one _).1)⟩

/-- The masked cutoff in Section 11 is the big cutoff minus
the weighted lower cutoffs. The identity gives the derivative used in
Section 11. -/
theorem patch_masked_cutoff_eq_sub_sum (hI : I.Finite) (D : Hole d)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → holeGen p H i = holeGen p H j →
        Disjoint (tsupport (holeCutoff p H i)) (tsupport (holeCutoff p H j)))
    (hconst : ∀ i ∈ I, EqOn (holeCutoff p H D) (fun _ => holeCutoff p H D i.rootCenter)
      (tsupport (holeCutoff p H i))) (x : Vec d) :
    let χ := holeCutoff p H D
    let Pi := ∏ᶠ i ∈ I, (1 - holeCutoff p H i x)
    let ω := fun i : Hole d => holeCutoff p H i x *
      ∏ᶠ (j ∈ I) (_ : holeGen p H i < holeGen p H j), (1 - holeCutoff p H j x)
    Pi * χ x = χ x - ∑ᶠ i ∈ I, χ i.rootCenter * ω i := by
  classical
  intro χ Pi ω
  have h := (patch_generation_weight_identities hI hdis x).2
  change Pi = 1 - ∑ᶠ i ∈ I, ω i at h
  rw [h, sub_mul, one_mul]
  congr 1
  simp only [finsum_mem_eq_finite_toFinset_sum _ hI, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm (ω i)]
  exact patch_mul_generation_weight (hconst i (hI.mem_toFinset.mp hi)) x

end IsotropicDrift.Foundations.PatchCore
