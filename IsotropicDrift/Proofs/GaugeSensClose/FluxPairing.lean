/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Foundations.GaugeSens.ValueTerm
import IsotropicDrift.Foundations.GaugeSens.BlockIdentities
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic

/-!
# Pointwise bounds for the flux pairing

The paper, Section 12: on the exterior, `|𝐀_c Z| ≤ 3(|∇u| + |∇v|)` when
`|c| ≤ 2`, so the pairing of the flux with a field `(z₁, z₂)` is at most
`3(|∇u| + |∇v|)(|z₁| + |z₂|)`.
-/

public section

open PDE Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The magnitude of the potentials appearing in (S2). -/
@[expose] noncomputable def mixMag (c : Vec d → Mat d) {Q : Set (Vec d)} (u v : H1Function Q)
    (x : Vec d) : ℝ :=
  Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x) + vecNormSq (u.grad x + v.grad x) +
    vecNormSq (matVecMul (c x) (u.grad x) - matVecMul (c x).transpose (v.grad x)))

theorem vecEuclideanNorm_le_mixMag (c : Vec d → Mat d) {Q : Set (Vec d)} (u v : H1Function Q)
    (x : Vec d) :
    vecEuclideanNorm (u.grad x) ≤ mixMag c u v x ∧ vecEuclideanNorm (v.grad x) ≤ mixMag c u v x := by
  unfold mixMag vecEuclideanNorm
  have h₁ := vecNormSq_nonneg (u.grad x)
  have h₂ := vecNormSq_nonneg (v.grad x)
  have h₃ := vecNormSq_nonneg (u.grad x + v.grad x)
  have h₄ := vecNormSq_nonneg (matVecMul (c x) (u.grad x) - matVecMul (c x).transpose (v.grad x))
  exact ⟨Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith)⟩

theorem mixMag_nonneg (c : Vec d → Mat d) {Q : Set (Vec d)} (u v : H1Function Q) (x : Vec d) :
    0 ≤ mixMag c u v x := Real.sqrt_nonneg _

/-- The Cauchy–Schwarz bound for the pairing of the flux of a minimizer with a field. -/
theorem abs_flux_pairing_le (c : Mat d) (hc : IsUnit (symmPart c).det)
    (hc₂ : matOpNorm c ≤ 2) (u v z₁ z₂ : Vec d) :
    |(cgBlock c *ᵥ vec2 (u + v) (c *ᵥ u - cᵀ *ᵥ v)) ⬝ᵥ vec2 z₁ z₂| ≤
      3 * (vecEuclideanNorm u + vecEuclideanNorm v) *
        (vecEuclideanNorm z₁ + vecEuclideanNorm z₂) := by
  have hZ := Foundations.GaugeSens.cgBlock_mulVec_potentials_norm_le c hc hc₂ u v
  set Z := cgBlock c *ᵥ vec2 (u + v) (c *ᵥ u - cᵀ *ᵥ v) with hZdef
  have hW : Real.sqrt (vec2 z₁ z₂ ⬝ᵥ vec2 z₁ z₂) ≤ vecEuclideanNorm z₁ + vecEuclideanNorm z₂ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _), ?_⟩
    change (Sum.elim z₁ z₂) ⬝ᵥ (Sum.elim z₁ z₂) ≤ _
    rw [sumElim_dotProduct_sumElim]
    change vecNormSq z₁ + vecNormSq z₂ ≤ _
    rw [← vecEuclideanNorm_sq, ← vecEuclideanNorm_sq]
    nlinarith only [vecEuclideanNorm_nonneg z₁, vecEuclideanNorm_nonneg z₂]
  have hcs : |Z ⬝ᵥ vec2 z₁ z₂| ≤ Real.sqrt (Z ⬝ᵥ Z) * Real.sqrt (vec2 z₁ z₂ ⬝ᵥ vec2 z₁ z₂) := by
    have hZ0 : 0 ≤ Z ⬝ᵥ Z := Finset.sum_nonneg fun i _ => mul_self_nonneg (Z i)
    rw [← Real.sqrt_mul hZ0]
    apply Real.abs_le_sqrt
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Z (vec2 z₁ z₂)
    simpa [dotProduct, sq] using this
  calc |Z ⬝ᵥ vec2 z₁ z₂| ≤ _ := hcs
    _ ≤ (3 * (vecEuclideanNorm u + vecEuclideanNorm v)) *
        (vecEuclideanNorm z₁ + vecEuclideanNorm z₂) :=
      mul_le_mul hZ hW (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num) (add_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _)))

end IsotropicDrift.Construction

end
