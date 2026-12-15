/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Homogenization.Geometry.SignedPermutation
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Signed-permutation-invariant `2d × 2d` matrices have scalar blocks

If `X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ` is invariant under conjugation by
`diag(O, O)` for every signed permutation matrix `O`, then its four `d × d` blocks are scalar
multiples of the identity (Section 3 of the source). Conjugation by the sign matrices removes the
entries whose row and column indices differ, and conjugation by transpositions equates the
diagonal entries.
-/

public section

open Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- The common coordinate of a point of `Fin d ⊕ Fin d`. -/
def blockIdx : Fin d ⊕ Fin d → Fin d := Sum.elim id id

private theorem diag_conj_apply (s : Fin d → ℝ) (X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (a b : Fin d ⊕ Fin d) :
    (fromBlocks (diagonal s) 0 0 (diagonal s) * X * (fromBlocks (diagonal s) 0 0 (diagonal s))ᵀ)
      a b = Sum.elim s s a * X a b * Sum.elim s s b := by
  rw [fromBlocks_diagonal, diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]


/-- The `0/1` matrix of a coordinate permutation, as a signed permutation matrix. -/
private theorem isSigned_perm (σ : Equiv.Perm (Fin d)) :
    Homogenization.IsSignedPermutationMatrix
      ((fun i j => if i = σ j then 1 else 0 : Matrix (Fin d) (Fin d) ℝ)) :=
  ⟨σ, fun _ => 1, fun _ => Or.inl rfl, fun _ _ => rfl⟩

private theorem isSigned_diag (j₀ : Fin d) :
    Homogenization.IsSignedPermutationMatrix
      (diagonal (fun i => if i = j₀ then (-1 : ℝ) else 1)) := by
  refine ⟨Equiv.refl _, fun i => if i = j₀ then -1 else 1, fun i => ?_, fun i j => ?_⟩
  · by_cases h : i = j₀ <;> simp [h]
  · by_cases h : i = j
    · subst h; simp
    · simp [h]

private theorem perm_conj_apply (σ : Equiv.Perm (Fin d))
    (X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (a b : Fin d ⊕ Fin d) :
    (fromBlocks (fun i j => if i = σ j then 1 else 0 : Matrix (Fin d) (Fin d) ℝ) 0 0
        (fun i j => if i = σ j then 1 else 0 : Matrix (Fin d) (Fin d) ℝ) * X *
      (fromBlocks (fun i j => if i = σ j then 1 else 0 : Matrix (Fin d) (Fin d) ℝ) 0 0
        (fun i j => if i = σ j then 1 else 0 : Matrix (Fin d) (Fin d) ℝ))ᵀ) a b =
      X ((Equiv.sumCongr σ σ).symm a) ((Equiv.sumCongr σ σ).symm b) := by
  set τ := Equiv.sumCongr σ σ with hτ
  have hD : ∀ a c : Fin d ⊕ Fin d,
      (fromBlocks (fun i j => if i = σ j then 1 else 0 : Matrix (Fin d) (Fin d) ℝ) 0 0
        (fun i j => if i = σ j then 1 else 0 : Matrix (Fin d) (Fin d) ℝ)) a c =
        if τ.symm a = c then 1 else 0 := by
    intro a c
    rcases a with i | i <;> rcases c with k | k <;>
      simp [hτ, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.eq_symm_apply, Matrix.fromBlocks, eq_comm]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hD]
  simp [Finset.sum_ite_eq, mul_comm]

/-- Off-block-diagonal-coordinate entries vanish. -/
private theorem entry_eq_zero_of_ne
    {X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (h : ∀ O : Matrix (Fin d) (Fin d) ℝ, Homogenization.IsSignedPermutationMatrix O →
      fromBlocks O 0 0 O * X * (fromBlocks O 0 0 O)ᵀ = X)
    {a b : Fin d ⊕ Fin d} (hab : blockIdx a ≠ blockIdx b) : X a b = 0 := by
  have h1 := congrFun (congrFun (h _ (isSigned_diag (blockIdx a))) a) b
  rw [diag_conj_apply] at h1
  have ha : Sum.elim (fun i : Fin d => if i = blockIdx a then (-1 : ℝ) else 1)
      (fun i => if i = blockIdx a then (-1 : ℝ) else 1) a = -1 := by
    rcases a with i | i <;> simp [blockIdx]
  have hb : Sum.elim (fun i : Fin d => if i = blockIdx a then (-1 : ℝ) else 1)
      (fun i => if i = blockIdx a then (-1 : ℝ) else 1) b = 1 := by
    rcases b with i | i
    · have hne : i ≠ blockIdx a := fun e => hab e.symm
      simp [hne]
    · have hne : i ≠ blockIdx a := fun e => hab e.symm
      simp [hne]
  rw [ha, hb] at h1
  linarith

/-- Entries with the same coordinate on the same sides agree with those of a fixed coordinate. -/
private theorem entry_perm_invariant
    {X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (h : ∀ O : Matrix (Fin d) (Fin d) ℝ, Homogenization.IsSignedPermutationMatrix O →
      fromBlocks O 0 0 O * X * (fromBlocks O 0 0 O)ᵀ = X)
    (σ : Equiv.Perm (Fin d)) (a b : Fin d ⊕ Fin d) :
    X ((Equiv.sumCongr σ σ).symm a) ((Equiv.sumCongr σ σ).symm b) = X a b := by
  have h1 := congrFun (congrFun (h _ (isSigned_perm σ)) a) b
  rw [perm_conj_apply] at h1
  exact h1

private theorem entry_formula
    {X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (h : ∀ O : Matrix (Fin d) (Fin d) ℝ, Homogenization.IsSignedPermutationMatrix O →
      fromBlocks O 0 0 O * X * (fromBlocks O 0 0 O)ᵀ = X)
    (p q : Fin d → Fin d ⊕ Fin d) (hp : ∀ i, blockIdx (p i) = i) (hq : ∀ i, blockIdx (q i) = i)
    (hpσ : ∀ (σ : Equiv.Perm (Fin d)) i, (Equiv.sumCongr σ σ).symm (p i) = p (σ.symm i))
    (hqσ : ∀ (σ : Equiv.Perm (Fin d)) i, (Equiv.sumCongr σ σ).symm (q i) = q (σ.symm i))
    (i₀ i k : Fin d) :
    X (p i) (q k) = if i = k then X (p i₀) (q i₀) else 0 := by
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    have := entry_perm_invariant h (Equiv.swap i₀ i) (p i) (q i)
    rw [hpσ, hqσ, Equiv.symm_swap, Equiv.swap_apply_right] at this
    exact this.symm
  · simp only [hik, ↓reduceIte]
    exact entry_eq_zero_of_ne h (by rw [hp, hq]; exact hik)

/-- A matrix on `Fin d ⊕ Fin d` invariant under conjugation by `diag(O, O)` for every signed
permutation matrix `O` has four scalar blocks `ξ₁ 1`, `μ 1`, `ν 1`, `ξ₂ 1`. -/
theorem blocks_scalar_of_signedPerm_invariant'
    (X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (h : ∀ O : Matrix (Fin d) (Fin d) ℝ, Homogenization.IsSignedPermutationMatrix O →
      fromBlocks O 0 0 O * X * (fromBlocks O 0 0 O)ᵀ = X) :
    ∃ ξ₁ ξ₂ μ ν : ℝ, X = fromBlocks (ξ₁ • 1) (μ • 1) (ν • 1) (ξ₂ • 1) := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨0, 0, 0, 0, ?_⟩
    ext a b
    rcases a with i | i <;> exact i.elim0
  · let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    have hl : ∀ i, blockIdx (Sum.inl i : Fin d ⊕ Fin d) = i := fun _ => rfl
    have hr : ∀ i, blockIdx (Sum.inr i : Fin d ⊕ Fin d) = i := fun _ => rfl
    have hlσ : ∀ (σ : Equiv.Perm (Fin d)) i, (Equiv.sumCongr σ σ).symm (Sum.inl i) =
        Sum.inl (σ.symm i) := fun σ i => by simp [Equiv.sumCongr_symm]
    have hrσ : ∀ (σ : Equiv.Perm (Fin d)) i, (Equiv.sumCongr σ σ).symm (Sum.inr i) =
        Sum.inr (σ.symm i) := fun σ i => by simp [Equiv.sumCongr_symm]
    refine ⟨X (Sum.inl i₀) (Sum.inl i₀), X (Sum.inr i₀) (Sum.inr i₀), X (Sum.inl i₀) (Sum.inr i₀),
      X (Sum.inr i₀) (Sum.inl i₀), ?_⟩
    ext a b
    rcases a with i | i <;> rcases b with k | k
    · rw [entry_formula h Sum.inl Sum.inl hl hl hlσ hlσ i₀ i k]
      simp [Matrix.one_apply]
    · rw [entry_formula h Sum.inl Sum.inr hl hr hlσ hrσ i₀ i k]
      simp [Matrix.one_apply]
    · rw [entry_formula h Sum.inr Sum.inl hr hl hrσ hlσ i₀ i k]
      simp [Matrix.one_apply]
    · rw [entry_formula h Sum.inr Sum.inr hr hr hrσ hrσ i₀ i k]
      simp [Matrix.one_apply]

/-- A *symmetric* `2d × 2d` matrix invariant under conjugation by `diag(O, O)`
for every signed permutation matrix `O` has the block form `ξ₁ 1`, `μ 1`, `μ 1`, `ξ₂ 1` (Section 3).
Symmetry is needed to have the same `μ` off the diagonal; without it use
`blocks_scalar_of_signedPerm_invariant'`. -/
theorem blocks_scalar_of_signedPerm_invariant
    (X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (hX : Xᵀ = X)
    (h : ∀ O : Matrix (Fin d) (Fin d) ℝ, Homogenization.IsSignedPermutationMatrix O →
      fromBlocks O 0 0 O * X * (fromBlocks O 0 0 O)ᵀ = X) :
    ∃ ξ₁ ξ₂ μ : ℝ, X = fromBlocks (ξ₁ • 1) (μ • 1) (μ • 1) (ξ₂ • 1) := by
  obtain ⟨ξ₁, ξ₂, μ, ν, hXe⟩ := blocks_scalar_of_signedPerm_invariant' X h
  by_cases hd : d = 0
  · subst hd
    refine ⟨0, 0, 0, ?_⟩
    ext a b
    rcases a with i | i <;> exact i.elim0
  · refine ⟨ξ₁, ξ₂, μ, ?_⟩
    have i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    have hsym := congrFun (congrFun hX (Sum.inl i₀)) (Sum.inr i₀)
    have hμν : μ = ν := by
      have h1 : X (Sum.inr i₀) (Sum.inl i₀) = X (Sum.inl i₀) (Sum.inr i₀) := hsym
      rw [hXe] at h1
      simpa [Matrix.one_apply] using h1.symm
    rw [← hμν] at hXe
    exact hXe

end IsotropicDrift.Foundations

end
