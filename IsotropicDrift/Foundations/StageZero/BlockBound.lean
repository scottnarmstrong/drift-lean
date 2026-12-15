/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import Mathlib.Analysis.Matrix.Order
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.LABlocks.OpNorm
import IsotropicDrift.Foundations.LABlocks.Quadratic
import IsotropicDrift.Foundations.LABlocks.SupDot

/-! # Stage-zero ellipticity of the doubled coefficient -/

public section

open Matrix
open scoped MatrixOrder

namespace IsotropicDrift.StageZero

open Foundations

private theorem cross_bound {c u v x : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hx : x ^ 2 ≤ c * u * v) :
    -2 * x ≤ Real.sqrt c * (u + v) := by
  have hs : (Real.sqrt c * (u + v)) ^ 2 = c * (u + v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc]
  have h : 4 * (c * u * v) ≤ c * (u + v) ^ 2 := by
    have ht : 0 ≤ c * (u - v) ^ 2 := mul_nonneg hc (sq_nonneg _)
    nlinarith only [ht]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg c) (add_nonneg hu hv))
  rw [hs, mul_pow]
  exact (mul_le_mul_of_nonneg_left hx (by norm_num)).trans (by norm_num; exact h)

/-- The pointwise upper bound in Section 10, from
the ellipticity in symmetric/skew form (Section 3). -/
theorem block_quadratic_le {d : ℕ} {a : PDE.Mat d} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (hs : 1 ≤ PDE.symmPart a)
    (hsk : PDE.symmPart a + (PDE.skewPart a)ᵀ * (PDE.symmPart a)⁻¹ * PDE.skewPart a ≤
      (1 + c₀) • 1)
    (X : Fin d ⊕ Fin d → ℝ) :
    X ⬝ᵥ (blockMatrix a *ᵥ X) ≤ (1 + 3 * Real.sqrt c₀) * (X ⬝ᵥ X) := by
  let s := PDE.symmPart a
  let k := PDE.skewPart a
  have hpd : s.PosDef := by
    rw [show s = 1 + (s - 1) by abel]
    exact PosDef.one.add_posSemidef (Matrix.le_iff.mp hs)
  obtain ⟨p, q, rfl⟩ : ∃ p q : PDE.Vec d, X = Sum.elim p q :=
    ⟨X ∘ Sum.inl, X ∘ Sum.inr, (Sum.elim_comp_inl_inr X).symm⟩
  let u := p ⬝ᵥ p
  let v := q ⬝ᵥ q
  have hu : 0 ≤ u := dot_self_nonneg' p
  have hv : 0 ≤ v := dot_self_nonneg' q
  have hq : q ⬝ᵥ (s⁻¹ *ᵥ q) ≤ v := by
    let w := s⁻¹ *ᵥ q
    have hsw : s *ᵥ w = q := by
      dsimp [w]
      rw [mulVec_mulVec, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit), one_mulVec]
    have hlow : w ⬝ᵥ w ≤ w ⬝ᵥ q := by
      rw [← hsw]
      simpa only [one_mulVec] using dot_mulVec_le_of_le hs w
    have hn : 0 ≤ (q - w) ⬝ᵥ (q - w) := dot_self_nonneg' _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w q] at hn
    change q ⬝ᵥ w ≤ q ⬝ᵥ q
    rw [dotProduct_comm w q] at hlow
    linarith only [hn, hlow]
  have hp : u ≤ p ⬝ᵥ (s *ᵥ p) := by
    simpa only [one_mulVec] using dot_mulVec_le_of_le hs p
  have hform : p ⬝ᵥ ((s + kᵀ * s⁻¹ * k) *ᵥ p) =
      p ⬝ᵥ (s *ᵥ p) + (k *ᵥ p) ⬝ᵥ (s⁻¹ *ᵥ (k *ᵥ p)) := by
    rw [add_mulVec, dotProduct_add]
    congr 1
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, transpose_transpose]
  have hsum := dot_mulVec_le_of_le_smul_one hsk p
  change p ⬝ᵥ ((s + kᵀ * s⁻¹ * k) *ᵥ p) ≤ (1 + c₀) * u at hsum
  rw [hform] at hsum
  have hk : (k *ᵥ p) ⬝ᵥ (s⁻¹ *ᵥ (k *ᵥ p)) ≤ c₀ * u := by
    linarith only [hsum, hp]
  have hk₀ := hpd.inv.posSemidef.dotProduct_mulVec_nonneg (k *ᵥ p)
  have hcross := sq_dot_mulVec_le hpd.inv q (k *ᵥ p)
  have hb : (q ⬝ᵥ (s⁻¹ *ᵥ (k *ᵥ p))) ^ 2 ≤ c₀ * u * v := by
    refine hcross.trans ?_
    rw [mul_comm (c₀ * u) v]
    exact mul_le_mul hq hk hk₀ hv
  have hcross' := cross_bound hc₀ hu hv hb
  have heq : (s⁻¹ *ᵥ (q - k *ᵥ p)) ⬝ᵥ (q - k *ᵥ p) =
      q ⬝ᵥ (s⁻¹ *ᵥ q) + (k *ᵥ p) ⬝ᵥ (s⁻¹ *ᵥ (k *ᵥ p)) -
        2 * (q ⬝ᵥ (s⁻¹ *ᵥ (k *ᵥ p))) := by
    have htr : (s⁻¹)ᵀ = s⁻¹ := hpd.inv.isHermitian.eq
    have hs' : (s⁻¹ *ᵥ q) ⬝ᵥ (k *ᵥ p) = q ⬝ᵥ (s⁻¹ *ᵥ (k *ᵥ p)) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, htr, dotProduct_comm]
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hs']
    rw [dotProduct_comm (s⁻¹ *ᵥ q) q, dotProduct_comm (s⁻¹ *ᵥ (k *ᵥ p)) q,
      dotProduct_comm (s⁻¹ *ᵥ (k *ᵥ p)) (k *ᵥ p)]
    ring
  rw [dotProduct_blockMatrix_mulVec, sumElim_dotProduct_sumElim]
  change p ⬝ᵥ (s *ᵥ p) + (s⁻¹ *ᵥ (q - k *ᵥ p)) ⬝ᵥ (q - k *ᵥ p) ≤ _
  rw [heq]
  have hc : c₀ ≤ Real.sqrt c₀ := by
    simpa only [Real.sqrt_sq hc₀] using Real.sqrt_le_sqrt (show c₀ ^ 2 ≤ c₀ from
      calc c₀ ^ 2 = c₀ * c₀ := sq _
           _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left hc₁ hc₀
           _ = c₀ := mul_one _)
  have hc' := mul_le_mul_of_nonneg_right hc hu
  have hv' := mul_nonneg (Real.sqrt_nonneg c₀) hv
  have hu' := mul_nonneg (Real.sqrt_nonneg c₀) hu
  change _ ≤ (1 + 3 * Real.sqrt c₀) * (u + v)
  linarith only [hsum, hq, hcross', hc', hv', hu']

end IsotropicDrift.StageZero
