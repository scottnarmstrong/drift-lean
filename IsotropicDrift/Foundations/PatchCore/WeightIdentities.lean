/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.Cutoff
import IsotropicDrift.Foundations.PatchCore.Weights
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Identities of the patch weights

The pointwise identities of Section 11 use the exact finite
products in the formula of Section 11.
-/

public section

open Set
open scoped Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ} {p : ConstructionParams d} {H : Set (Label d)} {D : Hole d}
  {I : Set (Hole d)}

private theorem patch_omega_finset (hI : I.Finite) (i : Hole d) (x : Vec d) :
    (∏ᶠ (j ∈ I) (_ : holeGen p H i < holeGen p H j), (1 - holeCutoff p H j x)) =
      ∏ j ∈ hI.toFinset.filter (fun j => holeGen p H i < holeGen p H j), (1 - holeCutoff p H j x) := by
  classical
  rw [finprod_mem_eq_finite_toFinset_prod _ hI, Finset.prod_filter]
  exact Finset.prod_congr rfl fun j _ => finprod_eq_if

/-- The nonnegative weights and the product identity of Section 11,
with the exact products of Section 11. -/
theorem patch_generation_weight_identities (hI : I.Finite)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → holeGen p H i = holeGen p H j →
        Disjoint (tsupport (holeCutoff p H i)) (tsupport (holeCutoff p H j)))
    (x : Vec d) :
    let Pi := ∏ᶠ i ∈ I, (1 - holeCutoff p H i x)
    let ω := fun i : Hole d => holeCutoff p H i x *
      ∏ᶠ (j ∈ I) (_ : holeGen p H i < holeGen p H j), (1 - holeCutoff p H j x)
    (0 ≤ Pi ∧ (∀ i ∈ I, 0 ≤ ω i)) ∧ Pi = 1 - ∑ᶠ i ∈ I, ω i := by
  classical
  dsimp only
  simp only [patch_omega_finset hI]
  simp only [finprod_mem_eq_finite_toFinset_prod _ hI, finsum_mem_eq_finite_toFinset_sum _ hI]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (holeCutoff_nonneg_le_one x).2
  · intro i hi
    exact generation_weight_nonneg hI.toFinset (holeGen p H) (fun j => holeCutoff p H j x)
      (fun _ _ => holeCutoff_nonneg_le_one x) (hI.mem_toFinset.mpr hi)
  · apply prod_one_sub_eq_one_sub_sum_generation_weights
    intro i hi j hj hne hgen
    by_cases h : holeCutoff p H i x = 0
    · rw [h, zero_mul]
    · have hx : x ∈ tsupport (holeCutoff p H i) := subset_closure h
      have hx' : x ∉ tsupport (holeCutoff p H j) :=
        Set.disjoint_left.mp (hdis i (hI.mem_toFinset.mp hi) j (hI.mem_toFinset.mp hj) hne hgen) hx
      rw [image_eq_zero_of_notMem_tsupport hx', mul_zero]

/-- The cutoff `χ` can be replaced by its value at the lower root on
the support of `ω_i`, as used in Section 11. -/
theorem patch_mul_generation_weight {i : Hole d}
    (hconst : EqOn (holeCutoff p H D) (fun _ => holeCutoff p H D i.rootCenter)
      (tsupport (holeCutoff p H i))) (x : Vec d) :
    let ω := holeCutoff p H i x *
      ∏ᶠ (j ∈ I) (_ : holeGen p H i < holeGen p H j), (1 - holeCutoff p H j x)
    holeCutoff p H D x * ω = holeCutoff p H D i.rootCenter * ω := by
  dsimp only
  by_cases hx : x ∈ tsupport (holeCutoff p H i)
  · rw [show holeCutoff p H D x = holeCutoff p H D i.rootCenter from hconst hx]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero, mul_zero]

end IsotropicDrift.Foundations.PatchCore
