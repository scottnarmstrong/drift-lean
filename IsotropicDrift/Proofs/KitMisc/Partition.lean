/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitBumps
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A signed-permutation invariant partition profile

An even difference of two smooth steps has integer translates summing to
one by telescoping. The coordinate product gives the lattice partition.
-/

public section

open Set PDE
open scoped BigOperators

namespace IsotropicDrift.Proofs.KitMisc

private noncomputable def smoothStep (x : ℝ) : ℝ :=
  (Real.smoothTransition (5 * x + 1 / 2) + 1 - Real.smoothTransition (5 * (-x) + 1 / 2)) / 2

private theorem smoothStep_smooth : ContDiff ℝ (⊤ : ℕ∞) smoothStep := by
  unfold smoothStep
  exact ((Real.smoothTransition.contDiff.comp (by fun_prop)).add contDiff_const |>.sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))).div_const 2

private theorem smoothStep_zero {x : ℝ} (hx : x ≤ -1 / 10) : smoothStep x = 0 := by
  rw [smoothStep, Real.smoothTransition.zero_of_nonpos (by linarith only [hx]),
    Real.smoothTransition.one_of_one_le (by linarith only [hx])]
  norm_num

private theorem smoothStep_one {x : ℝ} (hx : 1 / 10 ≤ x) : smoothStep x = 1 := by
  rw [smoothStep, Real.smoothTransition.one_of_one_le (by linarith only [hx]),
    Real.smoothTransition.zero_of_nonpos (by linarith only [hx])]
  norm_num

private theorem smoothStep_neg (x : ℝ) : smoothStep (-x) = 1 - smoothStep x := by
  simp only [smoothStep, neg_neg]
  ring

private noncomputable def partitionFactor (x : ℝ) : ℝ :=
  smoothStep (x + 1 / 2) - smoothStep (x - 1 / 2)

private theorem partitionFactor_smooth : ContDiff ℝ (⊤ : ℕ∞) partitionFactor := by
  unfold partitionFactor
  exact (smoothStep_smooth.comp (by fun_prop)).sub (smoothStep_smooth.comp (by fun_prop))

private theorem partitionFactor_even (x : ℝ) : partitionFactor (-x) = partitionFactor x := by
  have h₁ : -x + 1 / 2 = -(x - 1 / 2) := by ring
  have h₂ : -x - 1 / 2 = -(x + 1 / 2) := by ring
  rw [partitionFactor, h₁, h₂, smoothStep_neg, smoothStep_neg, partitionFactor]
  ring

private theorem partitionFactor_eq_zero {x : ℝ} (hx : 3 / 5 ≤ |x|) : partitionFactor x = 0 := by
  by_cases hn : 0 ≤ x
  · rw [abs_of_nonneg hn] at hx
    rw [partitionFactor, smoothStep_one (by linarith only [hx]),
      smoothStep_one (by linarith only [hx]), sub_self]
  · rw [abs_of_neg (lt_of_not_ge hn)] at hx
    rw [partitionFactor, smoothStep_zero (by linarith only [hx]),
      smoothStep_zero (by linarith only [hx]), sub_self]

private theorem partitionFactor_sum (x : ℝ) (N : ℕ) (hN : |x| + 2 < N) :
    ∑ k ∈ Finset.Ico (-(N : ℤ)) N, partitionFactor (x - (k : ℝ)) = 1 := by
  let f : ℤ → ℝ := fun k => smoothStep (x - (k : ℝ) + 1 / 2)
  have he (k : ℤ) : partitionFactor (x - (k : ℝ)) = f k - f (k + 1) := by
    unfold partitionFactor f
    rw [Int.cast_add, Int.cast_one]
    congr 2
    ring
  simp_rw [he, Finset.sum_Ico_int_sub]
  dsimp only [f]
  rw [Int.cast_neg, Int.cast_natCast,
    smoothStep_one (by linarith only [hN, neg_abs_le x]),
    smoothStep_zero (by linarith only [hN, le_abs_self x]), sub_zero]

private theorem partitionFactor_index (x : ℝ) (N : ℕ) (hN : |x| + 2 < N) (k : ℤ)
    (hk : partitionFactor (x - (k : ℝ)) ≠ 0) : k ∈ Finset.Ico (-(N : ℤ)) N := by
  have h := lt_of_not_ge (mt partitionFactor_eq_zero hk)
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  have h₁ : -(N : ℝ) ≤ (k : ℝ) := by linarith only [hl, hr, hN, neg_abs_le x]
  have h₂ : (k : ℝ) < (N : ℝ) := by linarith only [hl, hr, hN, le_abs_self x]
  exact Finset.mem_Ico.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private noncomputable def partitionProfile {d : ℕ} (x : Vec d) : ℝ :=
  ∏ i, partitionFactor (x i)

private theorem partitionProfile_support {d : ℕ} :
    tsupport (partitionProfile (d := d)) ⊆ cube 0 1.4 := by
  let K : Set (Vec d) := pi univ (fun _ => Icc (-(3 / 5 : ℝ)) (3 / 5))
  have hK : IsClosed K := isClosed_set_pi fun _ _ => isClosed_Icc
  have hsub : Function.support (partitionProfile (d := d)) ⊆ K := by
    intro x hx i _
    have hi : partitionFactor (x i) ≠ 0 :=
      fun h => hx (Finset.prod_eq_zero (Finset.mem_univ i) h)
    exact ⟨(abs_lt.mp (lt_of_not_ge (mt partitionFactor_eq_zero hi))).1.le,
      (abs_lt.mp (lt_of_not_ge (mt partitionFactor_eq_zero hi))).2.le⟩
  intro x hx i hi
  obtain ⟨hl, hr⟩ := closure_minimal hsub hK hx i hi
  change 0 - (1.4 : ℝ) / 2 < x i ∧ x i < 0 + (1.4 : ℝ) / 2
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

private theorem partitionProfile_invariant {d : ℕ} {O : Mat d}
    (hO : Homogenization.IsSignedPermutationMatrix O) (x : Vec d) :
    partitionProfile (matVecMul O x) = partitionProfile x := by
  classical
  obtain ⟨σ, s, hs, hO⟩ := hO
  have hrow (i : Fin d) : matVecMul O x (σ i) = s i * x i := by
    rw [matVecMul_apply, Finset.sum_eq_single i, hO, ite_eq_left rfl]
    · intro j _ hj
      rw [hO, ite_eq_right (fun h => hj (σ.injective h.symm)), zero_mul]
    · exact fun h => (h (Finset.mem_univ i)).elim
  unfold partitionProfile
  rw [← Equiv.prod_comp σ (fun j => partitionFactor (matVecMul O x j))]
  apply Finset.prod_congr rfl
  intro i _
  rw [hrow]
  rcases hs i with h | h
  · rw [h, one_mul]
  · rw [h, neg_one_mul, partitionFactor_even]

private theorem partitionProfile_sum {d : ℕ} (x : Vec d) :
    ∑ᶠ k : Fin d → ℤ, partitionProfile (x - latticePoint k) = 1 := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ i, |x i|) + 2)
  have hNi (i : Fin d) : |x i| + 2 < N :=
    (add_le_add_left (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i))
      2).trans_lt hN
  let S := Finset.Ico (-(N : ℤ)) N
  have hsub : Function.support (fun k : Fin d → ℤ => partitionProfile (x - latticePoint k)) ⊆
      Fintype.piFinset (fun _ : Fin d => S) := by
    intro k hk
    refine Fintype.mem_piFinset.mpr fun i => partitionFactor_index (x i) N (hNi i) (k i) ?_
    exact fun h => hk (Finset.prod_eq_zero (Finset.mem_univ i) h)
  rw [finsum_eq_sum_of_support_subset _ hsub]
  change ∑ k ∈ Fintype.piFinset (fun _ : Fin d => S),
    ∏ i, partitionFactor (x i - (k i : ℝ)) = 1
  rw [← Finset.prod_univ_sum (fun _ : Fin d => S) (fun i (k : ℤ) => partitionFactor (x i - k))]
  simp only [S, partitionFactor_sum _ N (hNi _), Finset.prod_const_one]

/-- A smooth signed-permutation invariant lattice partition with support
strictly inside the cube of side length 1.4. -/
theorem exists_partitionProfile (d : ℕ) : ∃ π : Vec d → ℝ, Construction.PartitionSpec π := by
  refine ⟨partitionProfile, ?_, fun _ => partitionProfile_invariant,
    partitionProfile_support, partitionProfile_sum⟩
  exact contDiff_prod fun i _ => partitionFactor_smooth.comp (contDiff_apply ℝ ℝ i)

end IsotropicDrift.Proofs.KitMisc
