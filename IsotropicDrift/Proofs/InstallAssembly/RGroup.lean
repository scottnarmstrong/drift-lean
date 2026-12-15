/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.KitSweep
import IsotropicDrift.Proofs.InstallAssembly.MatNorm
import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds

/-!
# The cutoff residual `𝐫_γ` of `p.install`(iii), pointwise

`𝐫_γ = [(u_γ - 1)(a'_t)ᵗ - 𝐏_γᵗ] ∇ζ_γ` (Section 13), set to zero outside `B_{1.50 R}`.
Where `|a'_t - Id| ≤ 1/4` in operator norm and `|∇ζ_γ| ≤ (.21 R)⁻¹`, it is bounded by
`2 (|u_γ - 1| + |𝐏_γ|) (.21 R)⁻¹` (Section 13, proof of `(iii)`).
-/

public section

open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `|aᵗ g| ≤ (5/4) |g|` when `|a - Id| ≤ 1/4` in operator norm. -/
theorem instAsm_transpose_apply_le {a : Mat d} (ha : OpNormLe (a - 1) (1 / 4)) (g : Vec d) :
    vecEuclideanNorm (matVecMul a.transpose g) ≤ (5 / 4) * vecEuclideanNorm g := by
  have hat : OpNormLe (a.transpose - 1) (1 / 4) := by
    have h := OpNormLe.transpose (by norm_num : (0 : ℝ) ≤ 1 / 4) ha
    rwa [Matrix.transpose_sub, Matrix.transpose_one] at h
  have h1 : matVecMul (1 : Mat d) g = g := Matrix.one_mulVec g
  have h2 : matVecMul (a.transpose - 1) g = matVecMul a.transpose g - matVecMul 1 g :=
    Matrix.sub_mulVec _ _ _
  have herr := hat g
  rw [h2, h1] at herr
  have h3 := vecEuclideanNorm_add_le (matVecMul a.transpose g - g) g
  rw [sub_add_cancel] at h3
  linarith only [herr, h3]

/-- **`p.install`(iii), pointwise.** -/
theorem instAsm_rGroup_pointwise (c : RepairCtx d) (kit : Kit d) (n : ℕ) (γ : GroupBall d)
    (w : InstallWitness d) {x : Vec d} {E : ℝ} (hE : 0 ≤ E)
    (hR : 0 < γ.radius)
    (hD : vecEuclideanNorm (w.dzeta x) ≤ (0.21 * γ.radius)⁻¹)
    (hprof : |w.u x - 1| + matNorm (c.pGroup kit n γ w x) ≤ E)
    (ha : OpNormLe (c.aNew n x - 1) (1 / 4)) :
    vecEuclideanNorm (c.rGroup kit n γ w x) ≤ 2 * E * (0.21 * γ.radius)⁻¹ := by
  classical
  have hR' : 0 ≤ (0.21 * γ.radius)⁻¹ := by positivity
  by_cases hx : x ∈ eBall γ.center (1.50 * γ.radius)
  · simp only [RepairCtx.rGroup, hx, ↓reduceIte]
    set D := w.dzeta x
    have h1 := vecEuclideanNorm_add_le ((w.u x - 1) • matVecMul (c.aNew n x).transpose D)
      (-(matVecMul (c.pGroup kit n γ w x).transpose D))
    rw [vecEuclideanNorm_neg, vecEuclideanNorm_smul, ← sub_eq_add_neg] at h1
    have h2 := instAsm_transpose_apply_le ha D
    have h3 := instAsm_vecNorm_matVecMul_transpose_le (c.pGroup kit n γ w x) D
    have hD0 := vecEuclideanNorm_nonneg D
    have hP0 := instAsm_matNorm_nonneg (c.pGroup kit n γ w x)
    have hu0 := abs_nonneg (w.u x - 1)
    have h4 : |w.u x - 1| * vecEuclideanNorm (matVecMul (c.aNew n x).transpose D) ≤
        |w.u x - 1| * ((5 / 4) * vecEuclideanNorm D) := mul_le_mul_of_nonneg_left h2 hu0
    have h5 : (|w.u x - 1| + matNorm (c.pGroup kit n γ w x)) * vecEuclideanNorm D ≤
        E * (0.21 * γ.radius)⁻¹ :=
      mul_le_mul hprof hD hD0 hE
    nlinarith only [h1, h3, h4, h5, hD0, hP0, hu0, hE, hR']
  · simp only [RepairCtx.rGroup, hx, ↓reduceIte]
    rw [vecEuclideanNorm_eq_zero_iff.mpr rfl]
    positivity

end IsotropicDrift.Construction

end
