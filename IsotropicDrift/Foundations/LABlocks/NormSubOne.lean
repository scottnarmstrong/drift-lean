/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.LABlocks.OpNorm
import IsotropicDrift.Foundations.LABlocks.Quadratic
import IsotropicDrift.Foundations.LABlocks.Spectral
import Mathlib.Analysis.Matrix.PosDef

/-!
# `|a - I| ≤ 2 c₀^{1/2}` from the ellipticity bounds in `(s, k)` form

For `a = s + k` with `s ≥ I` and `s + kᵗ s⁻¹ k ≤ (1 + c₀) I` we have `|a - I| ≤ 2 c₀^{1/2}` in the
Euclidean operator norm, provided `0 ≤ c₀ ≤ 1/4` (Section 3 of the source, where `c₀ ≤ 10⁻¹⁰`).
The smallness is necessary: `a = (1 + c₀) I` has `|a - I| = c₀ > 2 c₀^{1/2}` when `c₀ > 4`.
-/

public section

open scoped MatrixOrder
open Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

private theorem symm_add_skew' (a : PDE.Mat d) : PDE.symmPart a + PDE.skewPart a = a := by
  ext i j
  simp only [PDE.symmPart, PDE.skewPart, Matrix.add_apply]
  ring

private theorem posDef_of_one_le {s : Matrix (Fin d) (Fin d) ℝ} (h : 1 ≤ s) : s.PosDef := by
  have : s = 1 + (s - 1) := by abel
  rw [this]
  exact Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp h)

/-- Euclidean operator-norm bound `|a - I| ≤ 2 c₀^{1/2}` (norm in the form
`MatOpNormLE`, i.e. `|(a - I) x| ≤ 2 c₀^{1/2} |x|` for the Euclidean norm). -/
theorem norm_sub_one_le {a : PDE.Mat d} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1 / 4)
    (h₁ : 1 ≤ PDE.symmPart a)
    (h₂ : PDE.symmPart a + (PDE.skewPart a)ᵀ * (PDE.symmPart a)⁻¹ * PDE.skewPart a ≤
      (1 + c₀) • 1) :
    MatOpNormLE (a - 1) (2 * Real.sqrt c₀) := by
  set s := PDE.symmPart a with hs
  set k := PDE.skewPart a with hk
  have hpd : s.PosDef := posDef_of_one_le h₁
  have hsH : s.IsHermitian := hpd.isHermitian
  -- the quadratic form `kᵗ s⁻¹ k` is positive semidefinite
  have hq : (kᵀ * s⁻¹ * k).PosSemidef := by
    have := hpd.inv.posSemidef.conjTranspose_mul_mul_same k
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hsle : s ≤ (1 + c₀) • 1 := by
    refine le_trans ?_ h₂
    rw [Matrix.le_iff]
    simpa using hq
  -- symmetric part
  have hS : OpNormLE (s - 1) c₀ := by
    refine opNormLE_sub_one_of_loewner hsH hc₀ ?_ hsle
    have : (1 - c₀) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 := by
      rw [Matrix.le_iff]
      have : (1 : Matrix (Fin d) (Fin d) ℝ) - (1 - c₀) • 1 = c₀ • 1 := by module
      rw [this]
      exact Matrix.PosSemidef.one.smul hc₀
    exact this.trans h₁
  -- skew part
  have hK : OpNormLE k (3 / 2 * Real.sqrt c₀) := by
    intro x
    -- `(k x)·s⁻¹(k x) = x·(kᵗ s⁻¹ k) x ≤ c₀ |x|²`
    have hxx : (1 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ s *ᵥ x :=
      dot_mulVec_ge_of_smul_one_le (by rwa [one_smul]) x
    have h2x := dot_mulVec_le_of_le_smul_one h₂ x
    have hsum : x ⬝ᵥ (s + kᵀ * s⁻¹ * k) *ᵥ x = x ⬝ᵥ s *ᵥ x + x ⬝ᵥ (kᵀ * s⁻¹ * k) *ᵥ x := by
      rw [Matrix.add_mulVec, dotProduct_add]
    have hform : x ⬝ᵥ (kᵀ * s⁻¹ * k) *ᵥ x = (k *ᵥ x) ⬝ᵥ s⁻¹ *ᵥ (k *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, transpose_transpose]
    have hq0 : (k *ᵥ x) ⬝ᵥ s⁻¹ *ᵥ (k *ᵥ x) ≤ c₀ * (x ⬝ᵥ x) := by
      rw [← hform]; linarith
    -- `L⁻¹ |k x|² ≤ (k x)·s⁻¹(k x)`
    have hL : 0 < 1 + c₀ := by linarith
    have hinv := dot_mulVec_ge_of_smul_one_le (inv_smul_one_le_inv hpd hsle) (k *ᵥ x)
    have h5 : (1 + c₀)⁻¹ * ((k *ᵥ x) ⬝ᵥ (k *ᵥ x)) ≤ c₀ * (x ⬝ᵥ x) := hinv.trans hq0
    have h4 : (k *ᵥ x) ⬝ᵥ (k *ᵥ x) ≤ (1 + c₀) * c₀ * (x ⬝ᵥ x) := by
      calc (k *ᵥ x) ⬝ᵥ (k *ᵥ x) = (1 + c₀) * ((1 + c₀)⁻¹ * ((k *ᵥ x) ⬝ᵥ (k *ᵥ x))) := by
            field_simp
        _ ≤ (1 + c₀) * (c₀ * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left h5 hL.le
        _ = (1 + c₀) * c₀ * (x ⬝ᵥ x) := by ring
    have hr : Real.sqrt c₀ ^ 2 = c₀ := Real.sq_sqrt hc₀
    have h6 : (1 + c₀) * c₀ ≤ (3 / 2 * Real.sqrt c₀) ^ 2 := by
      rw [mul_pow, hr]; nlinarith
    have h7 : (k *ᵥ x) ⬝ᵥ (k *ᵥ x) ≤ (3 / 2 * Real.sqrt c₀ * euclNorm x) ^ 2 := by
      rw [mul_pow, euclNorm_sq]
      exact h4.trans (mul_le_mul_of_nonneg_right h6 (dot_self_nonneg' x))
    unfold euclNorm at h7 ⊢
    calc Real.sqrt ((k *ᵥ x) ⬝ᵥ (k *ᵥ x))
        ≤ Real.sqrt ((3 / 2 * Real.sqrt c₀ * Real.sqrt (x ⬝ᵥ x)) ^ 2) := Real.sqrt_le_sqrt h7
      _ = _ := Real.sqrt_sq (by positivity)
  intro x
  have hsplit : (a - 1) *ᵥ x = (s - 1) *ᵥ x + k *ᵥ x := by
    rw [← Matrix.add_mulVec]
    congr 1
    rw [← symm_add_skew' a]
    abel
  have hr : Real.sqrt c₀ ^ 2 = c₀ := Real.sq_sqrt hc₀
  have hr1 : Real.sqrt c₀ ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hc₁
  have hr0 : 0 ≤ Real.sqrt c₀ := Real.sqrt_nonneg _
  have hc : c₀ ≤ 1 / 2 * Real.sqrt c₀ := by nlinarith
  calc PDE.vecEuclideanNorm (PDE.matVecMul (a - 1) x)
      = euclNorm ((s - 1) *ᵥ x + k *ᵥ x) := by rw [← hsplit]; rfl
    _ ≤ euclNorm ((s - 1) *ᵥ x) + euclNorm (k *ᵥ x) := PDE.vecEuclideanNorm_add_le _ _
    _ ≤ c₀ * euclNorm x + 3 / 2 * Real.sqrt c₀ * euclNorm x := add_le_add (hS x) (hK x)
    _ ≤ 1 / 2 * Real.sqrt c₀ * euclNorm x + 3 / 2 * Real.sqrt c₀ * euclNorm x := by
        have := mul_le_mul_of_nonneg_right hc (euclNorm_nonneg x)
        linarith
    _ = 2 * Real.sqrt c₀ * PDE.vecEuclideanNorm x := by
        change _ = 2 * Real.sqrt c₀ * euclNorm x
        ring

end IsotropicDrift.Foundations

end
