/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.LABlocks.OpNorm
import IsotropicDrift.Foundations.LABlocks.Quadratic
import IsotropicDrift.Foundations.Deficit.FieldResponse
import PDEFoundation.Ambient.EllipticNormalization
import PDEFoundation.Ambient.MatrixPerturbation
import Mathlib.Tactic.NoncommRing

/-! # Square-root estimates off the obstacle

The pointwise matrix estimates in the proof of the claim,
Section 10.
-/

public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations.ContractionClaim

variable {d : ℕ}

/-- The symmetric part of a coefficient within distance `κ` of the identity has its
quadratic form between `1 - κ` and `1 + κ`. -/
theorem symmPart_bounds_of_sub_one {a : PDE.Mat d} {κ : ℝ} (h : MatOpNormLE (a - 1) κ) :
    (1 - κ) • (1 : PDE.Mat d) ≤ PDE.symmPart a ∧
      PDE.symmPart a ≤ (1 + κ) • (1 : PDE.Mat d) := by
  have hs : (PDE.symmPart a).IsHermitian :=
    (Matrix.isHermitian_iff_isSymm).2 (PDE.matTranspose_symmPart a)
  refine ⟨smul_one_le_of_dot_mulVec_ge hs fun v => ?_,
    le_smul_one_of_dot_mulVec_le hs fun v => ?_⟩
  · change (1 - κ) * PDE.vecNormSq v ≤ PDE.vecDot v (PDE.matVecMul (PDE.symmPart a) v)
    rw [PDE.vecDot_symmPart_matVecMul]
    exact PDE.one_sub_delta_mul_vecNormSq_le_vecDot_matVecMul_of_isMatrixPerturbationLE h v
  · change PDE.vecDot v (PDE.matVecMul (PDE.symmPart a) v) ≤ (1 + κ) * PDE.vecNormSq v
    rw [PDE.vecDot_symmPart_matVecMul]
    exact (le_abs_self _).trans
      (PDE.abs_vecDot_matVecMul_le_one_add_delta_mul_vecNormSq_of_isMatrixPerturbationLE h v)

private theorem norm_le_norm_one_add_mulVec {S : PDE.Mat d} (hS : S.PosSemidef)
    (x : PDE.Vec d) :
    PDE.vecEuclideanNorm x ≤ PDE.vecEuclideanNorm ((S + 1) *ᵥ x) := by
  apply (pow_le_pow_iff_left₀ (PDE.vecEuclideanNorm_nonneg _) (PDE.vecEuclideanNorm_nonneg _)
    (by decide : (2 : ℕ) ≠ 0)).mp
  rw [add_mulVec, one_mulVec, PDE.vecEuclideanNorm_sq, PDE.vecEuclideanNorm_sq]
  change x ⬝ᵥ x ≤ (S *ᵥ x + x) ⬝ᵥ (S *ᵥ x + x)
  simp only [add_dotProduct, dotProduct_add]
  have hdot : 0 ≤ S *ᵥ x ⬝ᵥ x := by
    rw [dotProduct_comm]
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x
  rw [dotProduct_comm x (S *ᵥ x)]
  linarith only [hdot, dot_self_nonneg' (S *ᵥ x)]

/-- The positive square root differs from the identity by at most `κ` when the
original symmetric part does. -/
theorem matOpNormLE_sqrt_symmPart_sub_one {a : PDE.Mat d} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : MatOpNormLE (a - 1) κ) (hS : (PDE.symmPart a).PosSemidef) :
    MatOpNormLE (CFC.sqrt (PDE.symmPart a) - 1) κ := by
  let S := PDE.symmPart a
  let T := CFC.sqrt S
  have hT : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hTT : T * T = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hprod : (T + 1) * (T - 1) = S - 1 := by
    calc
      (T + 1) * (T - 1) = T * T - 1 := by noncomm_ring
      _ = S - 1 := by rw [hTT]
  obtain ⟨hl, hu⟩ := symmPart_bounds_of_sub_one h
  have hbound := opNormLE_sub_one_of_loewner hS.isHermitian hκ hl hu
  intro x
  change PDE.vecEuclideanNorm ((T - 1) *ᵥ x) ≤ κ * PDE.vecEuclideanNorm x
  calc
    _ ≤ PDE.vecEuclideanNorm ((T + 1) *ᵥ ((T - 1) *ᵥ x)) :=
      norm_le_norm_one_add_mulVec hT _
    _ = PDE.vecEuclideanNorm ((S - 1) *ᵥ x) := by rw [mulVec_mulVec, hprod]
    _ ≤ _ := hbound x

/-- The energy off the obstacle controls the unweighted gradient, and the root
has operator norm at most two when the contrast is at most a half. -/
theorem vecEuclideanNorm_sq_sqrt_symmPart_bounds {a : PDE.Mat d} {κ : ℝ}
    (hκ : κ ≤ 1 / 2) (h : MatOpNormLE (a - 1) κ) (hS : (PDE.symmPart a).PosSemidef)
    (v : PDE.Vec d) :
    1 / 2 * PDE.vecEuclideanNorm v ^ 2 ≤
      PDE.vecEuclideanNorm (CFC.sqrt (PDE.symmPart a) *ᵥ v) ^ 2 ∧
    PDE.vecEuclideanNorm (CFC.sqrt (PDE.symmPart a) *ᵥ v) ≤ 2 * PDE.vecEuclideanNorm v := by
  obtain ⟨hl, hu⟩ := symmPart_bounds_of_sub_one h
  have hlv := dot_mulVec_ge_of_smul_one_le hl v
  have huv := dot_mulVec_le_of_le_smul_one hu v
  have hv := PDE.vecEuclideanNorm_nonneg v
  have hsq : PDE.vecEuclideanNorm v ^ 2 = v ⬝ᵥ v := PDE.vecEuclideanNorm_sq v
  rw [← vecEuclideanNorm_sq_sqrt_mulVec hS v, ← hsq] at hlv huv
  refine ⟨(mul_le_mul_of_nonneg_right (by linarith only [hκ]) (sq_nonneg _)).trans hlv, ?_⟩
  apply (pow_le_pow_iff_left₀ (PDE.vecEuclideanNorm_nonneg _) (mul_nonneg (by norm_num) hv)
    (by decide : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow]
  exact huv.trans (mul_le_mul_of_nonneg_right (by linarith only [hκ]) (sq_nonneg _))

end IsotropicDrift.Foundations.ContractionClaim

end
