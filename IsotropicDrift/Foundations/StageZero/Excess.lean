/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.Excess
public import IsotropicDrift.Foundations.LABlocks.OpNorm
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.LABlocks.Quadratic
import IsotropicDrift.Foundations.LABlocks.SupDot

/-! # The stage-zero excess perturbation bound -/

public section

open Matrix
open scoped MatrixOrder

namespace IsotropicDrift.StageZero

open Foundations

private theorem half_one_le_bSigma {d : ℕ} {σ : ℝ} (hσ : 1 ≤ σ) (hσ₂ : σ ≤ 2) :
    (1 / 2 : ℝ) • (1 : Mat2 d) ≤ bSigma σ := by
  have hp : 0 < σ := zero_lt_one.trans_le hσ
  have hi : 1 / 2 ≤ σ⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by norm_num) hp]
    simpa only [one_mul] using hσ₂
  apply smul_one_le_of_dot_mulVec_ge (Matrix.isHermitian_iff_isSymm.mpr (isSymm_bSigma _))
  intro v
  obtain ⟨p, q, rfl⟩ : ∃ p q : PDE.Vec d, v = Sum.elim p q :=
    ⟨v ∘ Sum.inl, v ∘ Sum.inr, (Sum.elim_comp_inl_inr v).symm⟩
  rw [dotProduct_bSigma_mulVec, sumElim_dotProduct_sumElim, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hσ) (dot_self_nonneg' _))
    (mul_le_mul_of_nonneg_right hi (dot_self_nonneg' _))

private theorem le_smul_one_of_opNormLE {d : ℕ} {Y : Mat2 d} {t : ℝ}
    (hY : Y.IsSymm) (ht : 0 ≤ t) (h : OpNormLE Y t) : Y ≤ t • 1 := by
  apply le_smul_one_of_dot_mulVec_le (Matrix.isHermitian_iff_isSymm.mpr hY)
  intro v
  have hcs := sq_dot_mulVec_le (Matrix.PosDef.one (n := Fin d ⊕ Fin d) (R := ℝ)) v (Y *ᵥ v)
  simp only [one_mulVec] at hcs
  have h2 := pow_le_pow_left₀ (euclNorm_nonneg _) (h v) 2
  rw [euclNorm_sq, mul_pow, euclNorm_sq] at h2
  apply le_of_sq_le_sq _ (mul_nonneg ht (dot_self_nonneg' v))
  calc
    _ ≤ (v ⬝ᵥ v) * ((Y *ᵥ v) ⬝ᵥ (Y *ᵥ v)) := hcs
    _ ≤ (v ⬝ᵥ v) * (t ^ 2 * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left h2 (dot_self_nonneg' v)
    _ = _ := by ring

/-- The perturbation inequality (Section 10). The upper order
input is the subadditive tiling estimate of l.cg(b). The mean excess input is
the bound on the last line of Section 10, from t.contraction
(Section 4). Here t is an upper bound on the operator norm of Y. -/
theorem excess_le_quarter_add_two {d : ℕ} {A X Y : Mat2 d} {σ ε t : ℝ}
    (hA : A.IsSymm) (hX : X.IsSymm) (hY : Y.IsSymm)
    (hσ : 1 ≤ σ) (hσ₂ : σ ≤ 2) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hsub : A ≤ X + Y) (hmean : matrixExcess X σ ≤ ε / 4) (hYnorm : OpNormLE Y t) :
    matrixExcess A σ ≤ ε / 4 + 2 * t := by
  have hσp := zero_lt_one.trans_le hσ
  have hBound : X ≤ (1 + ε / 4) • bSigma σ :=
    Matrix.le_iff.mpr ((matrixExcess_le_iff hX hσp (by positivity)).mp hmean)
  have hYBound := le_smul_one_of_opNormLE hY ht hYnorm
  have hB : t • (1 : Mat2 d) ≤ (2 * t) • bSigma σ := by
    have H := smul_le_smul_of_nonneg_left (half_one_le_bSigma (d := d) hσ hσ₂)
      (show 0 ≤ 2 * t by positivity)
    rwa [smul_smul, show 2 * t * (1 / 2 : ℝ) = t by ring] at H
  apply (matrixExcess_le_iff hA hσp (by positivity)).mpr
  apply Matrix.le_iff.mp
  calc
    A ≤ X + Y := hsub
    _ ≤ (1 + ε / 4) • bSigma σ + (2 * t) • bSigma σ :=
      add_le_add hBound (hYBound.trans hB)
    _ = (1 + (ε / 4 + 2 * t)) • bSigma σ := by rw [← add_smul, add_assoc]

end IsotropicDrift.StageZero
