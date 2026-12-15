/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.Defs

/-!
# Transposition of the coefficient field

The paper, Lemma `l.cg`(d): `A(U; cᵗ) = D A(U; c) D` with
`D = diag(I, -I)`.  No hypothesis on `U` or `c` is needed.
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}

/-- The reflection `D = diag(I, -I)`. -/
@[expose] def cgReflection (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem transpose_cgReflection : (cgReflection d)ᵀ = cgReflection d := by
  simp [cgReflection, fromBlocks_transpose]

theorem cgReflection_mulVec (a b : PDE.Vec d) :
    cgReflection d *ᵥ Sum.elim a b = Sum.elim a (-b) := by
  simp [cgReflection, fromBlocks_mulVec, neg_mulVec]

private theorem reflected_quadratic (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (a b : PDE.Vec d) :
    Sum.elim a b ⬝ᵥ ((cgReflection d * M * cgReflection d) *ᵥ Sum.elim a b) =
      Sum.elim a (-b) ⬝ᵥ (M *ᵥ Sum.elim a (-b)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_cgReflection, cgReflection_mulVec]

/-- The pointwise block matrix of the transposed coefficient. -/
theorem blockMatrix_transpose (m : PDE.Mat d) :
    blockMatrix mᵀ = cgReflection d * blockMatrix m * cgReflection d := by
  have hs : PDE.symmPart mᵀ = PDE.symmPart m := by
    ext i j
    simp [PDE.symmPart, add_comm]
  have hk : PDE.skewPart mᵀ = -PDE.skewPart m := by
    ext i j
    simp only [PDE.skewPart, transpose_apply, Matrix.neg_apply]
    ring
  unfold blockMatrix cgReflection
  rw [hs, hk]
  simp [fromBlocks_multiply, transpose_neg]

private theorem isSolenoidalZero_neg {g : PDE.Vec d → PDE.Vec d}
    (hg : IsSolenoidalZero U g) : IsSolenoidalZero U (fun x => -g x) := by
  refine ⟨fun i => (hg.1 i).neg, fun ψ => ?_⟩
  have h : ∀ x, PDE.vecDot (-g x) (ψ.grad x) = -PDE.vecDot (g x) (ψ.grad x) := by
    intro x
    simp [PDE.vecDot]
  simp only [h]
  rw [integral_neg, hg.2 ψ, neg_zero]

private theorem cgEnergies_transpose_subset (c : PDE.Vec d → PDE.Mat d) (p q : PDE.Vec d) :
    cgEnergies U (fun x => (c x)ᵀ) p q ⊆ cgEnergies U c p (-q) := by
  rintro e ⟨φ, g, hg, rfl⟩
  refine ⟨φ, fun x => -g x, isSolenoidalZero_neg hg, ?_⟩
  congr 1
  funext x
  rw [blockMatrix_transpose, reflected_quadratic, neg_add]

/-- Transposing the coefficient field reflects the flux load. -/
theorem cgEnergies_transpose (c : PDE.Vec d → PDE.Mat d) (p q : PDE.Vec d) :
    cgEnergies U (fun x => (c x)ᵀ) p q = cgEnergies U c p (-q) := by
  refine Set.Subset.antisymm (cgEnergies_transpose_subset c p q) ?_
  have h := cgEnergies_transpose_subset (U := U) (fun x => (c x)ᵀ) p (-q)
  simpa only [transpose_transpose, neg_neg] using h

/-- `D A D` is the coarse-grained matrix of the transposed field. -/
theorem IsCoarseGrained.transpose {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hA : IsCoarseGrained U c A) :
    IsCoarseGrained U (fun x => (c x)ᵀ) (cgReflection d * A * cgReflection d) := by
  refine ⟨?_, fun p q => ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_cgReflection, hA.1.eq, Matrix.mul_assoc]
  · rw [cgEnergies_transpose, reflected_quadratic]
    exact hA.2 p (-q)

/-- **Transposition** (`l.cg`(d)). -/
theorem coarseGrained_transpose {A B : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hA : IsCoarseGrained U c A) (hB : IsCoarseGrained U (fun x => (c x)ᵀ) B) :
    B = cgReflection d * A * cgReflection d :=
  hB.unique hA.transpose

end IsotropicDrift.Foundations
