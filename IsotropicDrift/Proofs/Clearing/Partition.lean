/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitBumps
import Homogenization.Geometry.SignedPermutation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # A smooth lattice partition with the support required by the kit -/

public section

open Set
open scoped BigOperators

namespace IsotropicDrift.Construction

private noncomputable def transition (x : ℝ) : ℝ :=
  Real.smoothTransition ((x + 0.65) / 0.3)

private noncomputable def patch (x : ℝ) : ℝ :=
  transition x - transition (x - 1)

private theorem transition_zero {x : ℝ} (hx : x ≤ -0.65) : transition x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith only [hx]) (by norm_num))

private theorem transition_one {x : ℝ} (hx : -0.35 ≤ x) : transition x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by norm_num)).mpr
    (by linarith only [hx]))

private theorem patch_zero {x : ℝ} (hx : x ≤ -0.65 ∨ 0.65 ≤ x) : patch x = 0 := by
  rcases hx with h | h
  · rw [patch, transition_zero h, transition_zero (by linarith only [h]), sub_self]
  · rw [patch, transition_one (by linarith only [h]), transition_one (by linarith only [h]), sub_self]

private theorem transition_reflect (x : ℝ) : transition (-x) = 1 - transition (x - 1) := by
  let u : ℝ := (x - 1 + 0.65) / 0.3
  have he : (-x + 0.65) / 0.3 = 1 - u := by dsimp [u]; ring
  unfold transition
  rw [he]
  change Real.smoothTransition (1 - u) = 1 - Real.smoothTransition u
  unfold Real.smoothTransition
  rw [sub_sub_cancel]
  have hp := Real.smoothTransition.pos_denom u
  rw [add_comm (expNegInvGlue (1 - u))]
  field_simp [hp.ne']
  ring

private theorem patch_even (x : ℝ) : patch (-x) = patch x := by
  unfold patch
  rw [transition_reflect, show -x - 1 = -(x + 1) by ring, transition_reflect, add_sub_cancel_right]
  ring

private theorem patch_smooth : ContDiff ℝ (⊤ : ℕ∞) patch := by
  unfold patch transition
  fun_prop

private noncomputable def patchIndices (x : ℝ) : Finset ℤ := {⌊x⌋, ⌊x⌋ + 1}

private theorem patch_zero_outside (x : ℝ) (k : ℤ) (hk : k ∉ patchIndices x) :
    patch (x - k) = 0 := by
  have h₀ := Int.floor_le x
  have h₁ := Int.lt_floor_add_one x
  have hi : k ≤ ⌊x⌋ - 1 ∨ ⌊x⌋ + 2 ≤ k := by
    simp only [patchIndices, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    omega
  rcases hi with hi | hi
  · have h : (k : ℝ) ≤ (⌊x⌋ : ℝ) - 1 := by exact_mod_cast hi
    exact patch_zero (Or.inr (by linarith only [h, h₀]))
  · have h : (⌊x⌋ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hi
    exact patch_zero (Or.inl (by linarith only [h, h₁]))

private theorem patch_sum (x : ℝ) : ∑ k ∈ patchIndices x, patch (x - k) = 1 := by
  have h₀ := Int.floor_le x
  have h₁ := Int.lt_floor_add_one x
  have hne : ⌊x⌋ ∉ ({⌊x⌋ + 1} : Finset ℤ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [patchIndices, Finset.sum_insert hne, Finset.sum_singleton]
  simp only [patch, Int.cast_add, Int.cast_one]
  rw [show x - ((⌊x⌋ : ℝ) + 1) = x - ⌊x⌋ - 1 by ring]
  rw [transition_one (x := x - ⌊x⌋) (by linarith only [h₀]),
    transition_zero (x := x - ⌊x⌋ - 1 - 1) (by linarith only [h₁]), sub_zero, sub_add_cancel]

/-- The smooth partition profile required by the kit exists in every dimension. -/
theorem exists_clearing_partition (d : ℕ) : ∃ π : PDE.Vec d → ℝ, PartitionSpec π := by
  classical
  let π : PDE.Vec d → ℝ := fun x => ∏ i, patch (x i)
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · have hcoord (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x : PDE.Vec d => patch (x i)) :=
      patch_smooth.comp (contDiff_apply ℝ ℝ i)
    dsimp only [π]
    fun_prop
  · rintro O ⟨σ, s, hs, hO⟩ x
    have he (i : Fin d) : PDE.matVecMul O x (σ i) = s i * x i := by
      unfold PDE.matVecMul
      rw [Finset.sum_eq_single i]
      · rw [hO, ite_eq_left rfl]
      · intro j _ hji
        rw [hO, ite_eq_right (fun h => hji (σ.injective h.symm)), zero_mul]
      · simp
    change (∏ i, patch (PDE.matVecMul O x i)) = ∏ i, patch (x i)
    rw [← Equiv.prod_comp σ (fun i => patch (PDE.matVecMul O x i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [he]
    rcases hs i with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul, patch_even]
  · let U : Set (PDE.Vec d) := ⋂ i, (fun x : PDE.Vec d => x i) ⁻¹' Icc (-0.65 : ℝ) 0.65
    have hU : IsClosed U := isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
    have hS : Function.support π ⊆ U := by
      intro x hx
      apply mem_iInter.mpr
      intro i
      change x i ∈ Icc (-0.65 : ℝ) 0.65
      by_contra h
      apply hx
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [mem_Icc, not_and_or] at h
      exact patch_zero (h.imp (fun h => (lt_of_not_ge h).le) (fun h => (lt_of_not_ge h).le))
    intro x hx
    have h := (closure_minimal hS hU) hx
    intro i _
    have hi : x i ∈ Icc (-0.65 : ℝ) 0.65 := mem_iInter.mp h i
    change x i ∈ Ioo (0 - 1.4 / 2) (0 + 1.4 / 2)
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  · intro x
    let T := Fintype.piFinset fun i => patchIndices (x i)
    have hT : Function.support (fun k : Fin d → ℤ => π (x - latticePoint k)) ⊆ ↑T := by
      intro k hk
      change k ∈ T
      rw [Fintype.mem_piFinset]
      intro i
      by_contra hi
      exact hk (Finset.prod_eq_zero (Finset.mem_univ i) (patch_zero_outside (x i) (k i) hi))
    rw [finsum_eq_sum_of_support_subset _ hT]
    change ∑ k ∈ T, ∏ i, patch (x i - k i) = 1
    rw [← Finset.prod_univ_sum (fun i => patchIndices (x i)) (fun i k => patch (x i - k))]
    simp only [patch_sum, Finset.prod_const_one]

end IsotropicDrift.Construction
