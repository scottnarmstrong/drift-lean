/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.OpNorm

/-!
# The bookkeeping of (H3) (Section 5)

The bound `|ρ_{n+1} - 1| + |h_{n+1}| ≤ ½ c_eff (1 - 2^{-(n+2)})`: the update adds at most `e`
to `|ρ_n - 1| + |h_n|` and the installation at most `2(|g - 1| + |h^add|) ≤ e`.
-/

public section

open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem matVecMul_add' (A B : Mat d) (ξ : Vec d) :
    matVecMul (A + B) ξ = matVecMul A ξ + matVecMul B ξ :=
  Matrix.add_mulVec A B ξ

theorem matVecMul_sub' (A B : Mat d) (ξ : Vec d) :
    matVecMul (A - B) ξ = matVecMul A ξ - matVecMul B ξ :=
  Matrix.sub_mulVec A B ξ

theorem matVecMul_smul' (c : ℝ) (A : Mat d) (ξ : Vec d) :
    matVecMul (c • A) ξ = c • matVecMul A ξ :=
  Matrix.smul_mulVec c A ξ

/-- The one-step bound: update by at most `e`, installation by `2(|g-1| + |h^add|) ≤ e`. -/
theorem h3_op_bound {hn h' hnew ha : Mat d} {rn r' rnew g s2 A0 e : ℝ}
    (hrnew : rnew = g * r') (hhnew : hnew = g • h' + ha)
    (hn_b : ∀ ξ, vecEuclideanNorm (matVecMul hn ξ) ≤ (A0 - |rn - 1|) * vecEuclideanNorm ξ)
    (hh' : OpNormLe (h' - hn) (e - |r' - rn|))
    (hpos : 0 < r') (hab : OpNormLe ha s2) (hs2 : 0 ≤ s2)
    (hg : |g - 1| + s2 ≤ e / 2) (hsmall : A0 + e ≤ 1) :
    ∀ ξ, vecEuclideanNorm (matVecMul hnew ξ) ≤ (A0 + 2 * e - |rnew - 1|) * vecEuclideanNorm ξ := by
  intro ξ
  have hN := vecEuclideanNorm_nonneg ξ
  have hs1 := abs_nonneg (g - 1)
  have hδ := abs_nonneg (r' - rn)
  -- the update
  have h1 : vecEuclideanNorm (matVecMul h' ξ) ≤
      (A0 - |rn - 1| + (e - |r' - rn|)) * vecEuclideanNorm ξ := by
    have : matVecMul h' ξ = matVecMul hn ξ + matVecMul (h' - hn) ξ := by
      rw [matVecMul_sub']; abel
    rw [this]
    calc vecEuclideanNorm (matVecMul hn ξ + matVecMul (h' - hn) ξ)
        ≤ vecEuclideanNorm (matVecMul hn ξ) + vecEuclideanNorm (matVecMul (h' - hn) ξ) :=
          vecEuclideanNorm_add_le _ _
      _ ≤ _ := by linarith only [hn_b ξ, hh' ξ]
  -- the installation
  have h2 : vecEuclideanNorm (matVecMul hnew ξ) ≤
      (1 + |g - 1|) * vecEuclideanNorm (matVecMul h' ξ) + s2 * vecEuclideanNorm ξ := by
    rw [hhnew, matVecMul_add', matVecMul_smul']
    refine (vecEuclideanNorm_add_le _ _).trans (add_le_add ?_ (hab ξ))
    rw [vecEuclideanNorm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg _)
    calc |g| = |(g - 1) + 1| := by ring_nf
      _ ≤ |g - 1| + |1| := abs_add_le _ _
      _ = 1 + |g - 1| := by rw [abs_one]; ring
  set b := A0 - |rn - 1| + (e - |r' - rn|) with hb
  have hrn : |r' - 1| ≤ |rn - 1| + |r' - rn| := by
    calc |r' - 1| = |(rn - 1) + (r' - rn)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hr1 : r' ≤ 1 + |r' - 1| := by linarith only [le_abs_self (r' - 1)]
  have hb2 : b + r' ≤ 2 := by linarith only [hb, hrn, hr1, hsmall, hδ]
  have hrnew' : |rnew - 1| ≤ |g - 1| * r' + |r' - 1| := by
    have : rnew - 1 = (g - 1) * r' + (r' - 1) := by rw [hrnew]; ring
    rw [this]
    calc |(g - 1) * r' + (r' - 1)| ≤ |(g - 1) * r'| + |r' - 1| := abs_add_le _ _
      _ = |g - 1| * r' + |r' - 1| := by rw [abs_mul, abs_of_pos hpos]
  have h3 : |g - 1| * (b + r') ≤ |g - 1| * 2 := mul_le_mul_of_nonneg_left hb2 hs1
  have key : (1 + |g - 1|) * b + s2 + |rnew - 1| ≤ A0 + 2 * e := by
    nlinarith only [hrnew', h3, hg, hrn, hb, hs2, hs1]
  calc vecEuclideanNorm (matVecMul hnew ξ)
      ≤ (1 + |g - 1|) * ((b) * vecEuclideanNorm ξ) + s2 * vecEuclideanNorm ξ := by
        refine h2.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith only [hs1])) le_rfl)
    _ ≤ (A0 + 2 * e - |rnew - 1|) * vecEuclideanNorm ξ := by
        nlinarith only [key, hN]

end IsotropicDrift.Construction

end
