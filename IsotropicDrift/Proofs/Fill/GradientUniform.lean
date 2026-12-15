/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.Generation
public import PDEFoundation.Ambient.EuclideanNorm

/-!
# Uniform bounds for a scalar gradient composition

At a point, unsigned cutoff coefficients are contractions. If at
most one cutoff contributes a nonzero gradient, only one additive
error can accumulate through all generations.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A generation composition with at most one nonzero source at a point
costs the largest source plus the initial field norm at that point. -/
theorem fillThrough_gradient_uniform
    (I : Finset (Label d)) (B : Label d → Set (Vec d))
    (ξ : Label d → Vec d → ℝ) (G : Label d → Vec d → Vec d)
    (hOff : ∀ β ∈ I, ∀ x ∉ B β, ξ β x = 0 ∧ G β x = 0)
    (hDisj : ∀ β ∈ I, ∀ γ ∈ I, β ≠ γ → β.generation = γ.generation → Disjoint (B β) (B γ))
    (Y : Vec d → Vec d) (x : Vec d) {l D : ℝ} (hl : vecEuclideanNorm (Y x) ≤ l) (hD : 0 ≤ D)
    (hξ : ∀ β ∈ I, ξ β x ∈ Icc (0 : ℝ) 1)
    (hG : ∀ β ∈ I, vecEuclideanNorm (G β x) ≤ D)
    (hUnique : ∀ β ∈ I, ∀ γ ∈ I, G β x ≠ 0 → G γ x ≠ 0 → β = γ) (j : ℕ) :
    vecEuclideanNorm (fillThrough I (fun β F y => (1 - ξ β y) • F y + G β y) j Y x) ≤ l + D := by
  classical
  let step := fun β (F : Vec d → Vec d) y => (1 - ξ β y) • F y + G β y
  let active := fun j => ∃ β ∈ I, β.generation < j ∧ G β x ≠ 0
  have hoff (β : Label d) (hβ : β ∈ I) (F : Vec d → Vec d) (y : Vec d) (hy : y ∉ B β) :
      step β F y = F y := by
    obtain ⟨ha, hb⟩ := hOff β hβ y hy
    simp only [step, ha, hb, sub_zero, one_smul, add_zero]
  have hmono (a b : ℕ) (hab : a ≤ b) :
      (if active a then D else 0) ≤ (if active b then D else 0) := by
    by_cases ha : active a
    · obtain ⟨β, hβ, hj, hβ'⟩ := ha
      have hb : active b := ⟨β, hβ, hj.trans_le hab, hβ'⟩
      rw [ite_eq_left ⟨β, hβ, hj, hβ'⟩, ite_eq_left hb]
    · rw [ite_eq_right ha]
      split
      · exact hD
      · rfl
  have hRun : ∀ j, vecEuclideanNorm (fillThrough I step j Y x) ≤ l + if active j then D else 0 := by
    intro j
    induction j with
    | zero =>
      have h : ¬ active 0 := fun ⟨_, _, hb, _⟩ => (Nat.not_lt_zero _) hb
      simpa only [fillThrough, ite_eq_right h, add_zero] using hl
    | succ j ih =>
      let V := fillThrough I step j Y
      by_cases hm : ∃ β ∈ I, β.generation = j ∧ x ∈ B β
      · obtain ⟨β, hβ, hj, hx⟩ := hm
        have he : fillGeneration I step j V x = step β V x := by
          rw [← hj]
          exact fillGeneration_eq_step_on_sample I step B hoff hDisj V β hβ hx
        rw [fillThrough, he]
        have hContract : vecEuclideanNorm ((1 - ξ β x) • V x) ≤ vecEuclideanNorm (V x) := by
          rw [vecEuclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr (hξ β hβ).2)]
          exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (sub_le_self _ (hξ β hβ).1)
        by_cases hz : G β x = 0
        · change vecEuclideanNorm ((1 - ξ β x) • V x + G β x) ≤ _
          rw [hz, add_zero]
          exact hContract.trans (ih.trans (add_le_add_right (hmono j (j + 1) (Nat.le_succ j)) _))
        · have hBefore : ¬ active j := by
            rintro ⟨γ, hγ, hj', hγ'⟩
            rw [hUnique γ hγ β hβ hγ' hz, hj] at hj'
            exact (Nat.lt_irrefl j) hj'
          have hAfter : active (j + 1) := ⟨β, hβ, hj.trans_lt (Nat.lt_succ_self j), hz⟩
          rw [ite_eq_right hBefore, add_zero] at ih
          rw [ite_eq_left hAfter]
          change vecEuclideanNorm ((1 - ξ β x) • V x + G β x) ≤ _
          exact (vecEuclideanNorm_add_le _ _).trans
            (add_le_add (hContract.trans ih) (hG β hβ))
      · rw [fillThrough, fillGeneration_eq_self_off_samples I step B hoff j V x
          (fun β hβ hj hx => hm ⟨β, hβ, hj, hx⟩)]
        exact ih.trans (add_le_add_right (hmono j (j + 1) (Nat.le_succ j)) _)
  exact (hRun j).trans (add_le_add_right (by split <;> [rfl; exact hD]) _)

end IsotropicDrift.Construction

end
