/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The supremum of `(v·P)² / (P·XP)` is `v·X⁻¹v`

Cauchy–Schwarz in the `X`-inner product, with equality at `P = X⁻¹ v`
(Lemma l.cg(c), Section 6 of the source).
-/

public section

open Matrix

namespace IsotropicDrift.Foundations

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem dot_mulVec_comm {X : Matrix n n ℝ} (hX : X.IsHermitian) (a b : n → ℝ) :
    a ⬝ᵥ X *ᵥ b = b ⬝ᵥ X *ᵥ a := by
  have hXt : Xᵀ = X := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hX.eq
  rw [Matrix.dotProduct_mulVec, ← hXt, Matrix.vecMul_transpose, hXt, dotProduct_comm]

omit [DecidableEq n] in
/-- Cauchy–Schwarz for the form `(a, b) ↦ a·Xb`, `X` positive definite. -/
theorem sq_dot_mulVec_le {X : Matrix n n ℝ} (hX : X.PosDef) (a b : n → ℝ) :
    (a ⬝ᵥ X *ᵥ b) ^ 2 ≤ (a ⬝ᵥ X *ᵥ a) * (b ⬝ᵥ X *ᵥ b) := by
  have hH := hX.isHermitian
  by_cases hb : b = 0
  · subst hb; simp
  have hpos : 0 < b ⬝ᵥ X *ᵥ b := hX.dotProduct_mulVec_pos hb
  have h0 := hX.posSemidef.dotProduct_mulVec_nonneg (a - ((a ⬝ᵥ X *ᵥ b) / (b ⬝ᵥ X *ᵥ b)) • b)
  simp only [star_trivial] at h0
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at h0
  rw [dot_mulVec_comm hH b a] at h0
  set s := b ⬝ᵥ X *ᵥ b with hs
  set t := a ⬝ᵥ X *ᵥ b with ht
  have h1 : 0 ≤ a ⬝ᵥ X *ᵥ a - t ^ 2 / s := by
    have : a ⬝ᵥ X *ᵥ a - t / s * t - (t / s * t - t / s * (t / s) * s) =
        a ⬝ᵥ X *ᵥ a - t ^ 2 / s := by field_simp; ring
    linarith
  have h2 : t ^ 2 / s ≤ a ⬝ᵥ X *ᵥ a := by linarith
  rw [div_le_iff₀ hpos] at h2
  exact h2

/-- `sup_P (v·P)² / (P·XP) = v·X⁻¹v` for positive definite `X`, attained at `P = X⁻¹ v`.
The index type is nonempty (otherwise the set is empty). -/
theorem sup_dot_sq_div_form [Nonempty n] {X : Matrix n n ℝ} (hX : X.PosDef) (v : n → ℝ) :
    IsLUB {r | ∃ P : n → ℝ, P ≠ 0 ∧ r = (v ⬝ᵥ P) ^ 2 / (P ⬝ᵥ X *ᵥ P)}
      (v ⬝ᵥ X⁻¹ *ᵥ v) := by
  have hH := hX.isHermitian
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  set w : n → ℝ := X⁻¹ *ᵥ v with hw
  have hXw : X *ᵥ w = v := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hvP : ∀ P : n → ℝ, v ⬝ᵥ P = w ⬝ᵥ X *ᵥ P := fun P => by
    rw [← hXw, dot_mulVec_comm hH w, dotProduct_comm, hXw]
  have hc : v ⬝ᵥ w = w ⬝ᵥ X *ᵥ w := by rw [hXw, dotProduct_comm]
  have hc0 : 0 ≤ v ⬝ᵥ w := by
    rw [hc]; simpa using hX.posSemidef.dotProduct_mulVec_nonneg w
  refine IsGreatest.isLUB ⟨?_, ?_⟩
  · by_cases hv : v = 0
    · have hw0 : v ⬝ᵥ w = 0 := by rw [hv]; simp
      refine ⟨Pi.single (Classical.arbitrary n) 1, ?_, ?_⟩
      · intro h
        have := congrFun h (Classical.arbitrary n)
        simp at this
      · rw [hw0, hv]; simp
    · have hw1 : w ≠ 0 := fun h => hv (by rw [← hXw, h, Matrix.mulVec_zero])
      have hpos : 0 < w ⬝ᵥ X *ᵥ w := hX.dotProduct_mulVec_pos hw1
      refine ⟨w, hw1, ?_⟩
      rw [← hc] at hpos ⊢
      field_simp
  · rintro r ⟨P, hP, rfl⟩
    have hpos : 0 < P ⬝ᵥ X *ᵥ P := hX.dotProduct_mulVec_pos hP
    rw [div_le_iff₀ hpos, hvP P]
    have := sq_dot_mulVec_le hX w P
    rw [← hc] at this
    exact this

end IsotropicDrift.Foundations

end
