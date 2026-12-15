/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockConj
public import Homogenization.Geometry.SignedPermutation

/-!
# Matrices invariant under signed permutations are block scalar

The paper, Sections 3 and 10: if `X` is invariant under
conjugation by `diag(O, O)` for every signed permutation `O`, then its blocks are `a Id`, `μ Id`,
`b Id`.
-/

@[expose] public section

open Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

private theorem signedPerm_of (σ : Equiv.Perm (Fin d)) (s : Fin d → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Homogenization.IsSignedPermutationMatrix
      (Matrix.of fun i j : Fin d => if i = σ j then s j else 0 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨σ, s, hs, fun _ _ => rfl⟩

private theorem conj_apply (σ : Equiv.Perm (Fin d)) (s : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (i k : Fin d) :
    ((Matrix.of fun i j : Fin d => if i = σ j then s j else 0 : Matrix (Fin d) (Fin d) ℝ)ᵀ * M *
      (Matrix.of fun i j : Fin d => if i = σ j then s j else 0 : Matrix (Fin d) (Fin d) ℝ)) i k =
      s i * s k * M (σ i) (σ k) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  simp [mul_comm, mul_left_comm]
  ring

/-- A `d × d` matrix invariant under conjugation by all signed permutation matrices is scalar. -/
theorem exists_smul_one_of_signedPermutation_invariant (M : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ R : Matrix (Fin d) (Fin d) ℝ, Homogenization.IsSignedPermutationMatrix R →
      Rᵀ * M * R = M) : ∃ m : ℝ, M = m • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  by_cases hne : Nonempty (Fin d)
  · obtain ⟨i0⟩ := hne
    have hoff : ∀ i k : Fin d, i ≠ k → M i k = 0 := by
      intro i k hik
      have := congrFun (congrFun (h _ (signedPerm_of (Equiv.refl (Fin d))
        (fun l => if l = i then -1 else 1) (fun l => by by_cases hl : l = i <;> simp [hl]))) i) k
      rw [conj_apply] at this
      simp [hik.symm] at this
      linarith
    have hdiag : ∀ i j : Fin d, M i i = M j j := by
      intro i j
      have := congrFun (congrFun (h _ (signedPerm_of (Equiv.swap i j) (fun _ => 1)
        (fun _ => Or.inl rfl))) i) i
      rw [conj_apply] at this
      simpa using this.symm
    refine ⟨M i0 i0, ?_⟩
    ext i k
    by_cases hik : i = k
    · subst hik; simp [hdiag i i0]
    · simp [Matrix.one_apply_ne hik, hoff i k hik]
  · refine ⟨0, ?_⟩
    ext i
    exact (hne ⟨i⟩).elim

theorem diagBlock_conj_fromBlocks (R A B C E : Matrix (Fin d) (Fin d) ℝ) :
    diagBlock Rᵀ * Matrix.fromBlocks A B C E * diagBlock R =
      Matrix.fromBlocks (Rᵀ * A * R) (Rᵀ * B * R) (Rᵀ * C * R) (Rᵀ * E * R) := by
  unfold diagBlock
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- **Block-scalar form.** A symmetric `2d × 2d` matrix invariant under conjugation by
`diag(O, O)` for every signed permutation `O` is `[[a Id, μ Id], [μ Id, b Id]]`. -/
theorem blockScalar_of_signedPermutation_invariant (X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (hsymm : X.IsSymm)
    (h : ∀ R : Matrix (Fin d) (Fin d) ℝ, Homogenization.IsSignedPermutationMatrix R →
      diagBlock Rᵀ * X * diagBlock R = X) :
    ∃ a μ b : ℝ, X = Matrix.fromBlocks (a • (1 : Matrix (Fin d) (Fin d) ℝ)) (μ • 1) (μ • 1)
      (b • 1) := by
  have hX := Matrix.fromBlocks_toBlocks X
  have key : ∀ R, Homogenization.IsSignedPermutationMatrix R →
      Rᵀ * X.toBlocks₁₁ * R = X.toBlocks₁₁ ∧ Rᵀ * X.toBlocks₁₂ * R = X.toBlocks₁₂ ∧
      Rᵀ * X.toBlocks₂₁ * R = X.toBlocks₂₁ ∧ Rᵀ * X.toBlocks₂₂ * R = X.toBlocks₂₂ := by
    intro R hR
    have h1 := h R hR
    conv_lhs at h1 => rw [← hX, diagBlock_conj_fromBlocks]
    exact Matrix.fromBlocks_inj.1 (h1.trans hX.symm)
  obtain ⟨a, ha⟩ := exists_smul_one_of_signedPermutation_invariant _ fun R hR => (key R hR).1
  obtain ⟨μ, hμ⟩ := exists_smul_one_of_signedPermutation_invariant _ fun R hR => (key R hR).2.1
  obtain ⟨ν, hν⟩ := exists_smul_one_of_signedPermutation_invariant _ fun R hR => (key R hR).2.2.1
  obtain ⟨b, hb⟩ := exists_smul_one_of_signedPermutation_invariant _ fun R hR => (key R hR).2.2.2
  have hT : X.toBlocks₂₁ = X.toBlocks₁₂ᵀ := by
    have h0 : Xᵀ = X := hsymm.eq
    have h1 := congrArg Matrix.toBlocks₁₂ h0
    rw [← hX, Matrix.fromBlocks_transpose] at h1
    simp only [Matrix.toBlocks_fromBlocks₁₂] at h1
    rw [← h1, Matrix.transpose_transpose]
  have h1 : ν • (1 : Matrix (Fin d) (Fin d) ℝ) = μ • 1 := by
    rw [← hν, hT, hμ]; simp
  refine ⟨a, μ, b, ?_⟩
  rw [← hX, ha, hμ, hν, h1, hb]

end IsotropicDrift.Foundations
