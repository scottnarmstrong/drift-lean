/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.CgEnergy
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.Potentials

/-!
# Pointwise block identities for gauge sensitivity

The paper, Section 12.
-/

public section

open Matrix

namespace IsotropicDrift.Foundations.GaugeSens

variable {d : ℕ}

private theorem flux_sub_skew (c : PDE.Mat d) (u v : PDE.Vec d) :
    c *ᵥ u - cᵀ *ᵥ v - PDE.skewPart c *ᵥ (u + v) =
      PDE.symmPart c *ᵥ (u - v) := by
  nth_rw 1 [← symmPart_add_skewPart c]
  rw [transpose_eq_symmPart_sub_skewPart, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub]
  abel

/-- Section 12, first identity in `e.S.AZ` evaluated at the two potential gradients. -/
theorem cgBlock_mulVec_potentials (c : PDE.Mat d) (hc : IsUnit (PDE.symmPart c).det)
    (u v : PDE.Vec d) :
    cgBlock c *ᵥ vec2 (u + v) (c *ᵥ u - cᵀ *ᵥ v) =
      vec2 (c *ᵥ u + cᵀ *ᵥ v) (u - v) := by
  let s := PDE.symmPart c
  let k := PDE.skewPart c
  let a := u + v
  let b := c *ᵥ u - cᵀ *ᵥ v
  have h₂ : (-(s⁻¹ * k)) *ᵥ a + s⁻¹ *ᵥ b = u - v := by
    rw [neg_mulVec, ← mulVec_mulVec, neg_add_eq_sub, ← mulVec_sub]
    change s⁻¹ *ᵥ (c *ᵥ u - cᵀ *ᵥ v - PDE.skewPart c *ᵥ (u + v)) = u - v
    rw [flux_sub_skew, mulVec_mulVec, nonsing_inv_mul _ hc, one_mulVec]
  have h₁ : (s + kᵀ * s⁻¹ * k) *ᵥ a + (-(kᵀ * s⁻¹)) *ᵥ b =
      c *ᵥ u + cᵀ *ᵥ v := by
    have he : (s + kᵀ * s⁻¹ * k) *ᵥ a + (-(kᵀ * s⁻¹)) *ᵥ b =
        s *ᵥ a - kᵀ *ᵥ ((-(s⁻¹ * k)) *ᵥ a + s⁻¹ *ᵥ b) := by
      simp only [add_mulVec, neg_mulVec, mulVec_add, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]
      abel
    rw [he, h₂, show kᵀ = -k from PDE.matTranspose_skewPart c, neg_mulVec, sub_neg_eq_add]
    change PDE.symmPart c *ᵥ (u + v) + PDE.skewPart c *ᵥ (u - v) =
      c *ᵥ u + cᵀ *ᵥ v
    rw [show c *ᵥ u = (PDE.symmPart c + PDE.skewPart c) *ᵥ u from
      congrArg (fun m => m *ᵥ u) (symmPart_add_skewPart c).symm]
    rw [transpose_eq_symmPart_sub_skewPart, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub]
    abel
  simp only [cgBlock_eq_blockMatrix, vec2_eq_sumElim, blockMatrix, fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact congrArg₂ Sum.elim h₁ h₂

private theorem dot_mulVec_transpose (c : PDE.Mat d) (u v : PDE.Vec d) :
    u ⬝ᵥ (cᵀ *ᵥ v) = v ⬝ᵥ (c *ᵥ u) := by
  rw [mulVec_transpose, dotProduct_comm u, ← dotProduct_mulVec]

/-- Section 12, the second identity in `e.S.AZ`. -/
theorem cgBlock_quad_potentials (c : PDE.Mat d) (hc : IsUnit (PDE.symmPart c).det)
    (u v : PDE.Vec d) :
    vec2 (u + v) (c *ᵥ u - cᵀ *ᵥ v) ⬝ᵥ (cgBlock c *ᵥ vec2 (u + v) (c *ᵥ u - cᵀ *ᵥ v)) =
      2 * (u ⬝ᵥ (PDE.symmPart c *ᵥ u)) + 2 * (v ⬝ᵥ (PDE.symmPart c *ᵥ v)) := by
  rw [cgBlock_mulVec_potentials c hc]
  simp only [vec2_eq_sumElim, sumElim_dotProduct_sumElim, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, dot_mulVec_transpose]
  rw [dotProduct_comm (c *ᵥ u) u, dotProduct_comm (c *ᵥ u) v,
    dotProduct_comm (cᵀ *ᵥ v) u, dotProduct_comm (cᵀ *ᵥ v) v]
  simp only [dot_mulVec_transpose, PDE.symmPart_eq_smul_add_transpose, smul_mulVec, add_mulVec,
    dotProduct_smul, dotProduct_add, smul_eq_mul]
  change _ = 2 * ((1 / 2 : ℝ) * (u ⬝ᵥ (c *ᵥ u) + u ⬝ᵥ (cᵀ *ᵥ u))) +
    2 * ((1 / 2 : ℝ) * (v ⬝ᵥ (c *ᵥ v) + v ⬝ᵥ (cᵀ *ᵥ v)))
  rw [dot_mulVec_transpose, dot_mulVec_transpose]
  ring

/-- Section 12, `e.S.mixed` evaluated at the four potential gradients. -/
theorem cgBlock_cross_sub (aPlus aMinus : PDE.Mat d) (hPlus : IsUnit (PDE.symmPart aPlus).det)
    (hMinus : IsUnit (PDE.symmPart aMinus).det) (uPlus vPlus uMinus vMinus : PDE.Vec d) :
    (cgBlock aPlus *ᵥ vec2 (uPlus + vPlus) (aPlus *ᵥ uPlus - aPlusᵀ *ᵥ vPlus)) ⬝ᵥ
        vec2 (uMinus + vMinus) (aMinus *ᵥ uMinus - aMinusᵀ *ᵥ vMinus) -
      (cgBlock aMinus *ᵥ vec2 (uMinus + vMinus) (aMinus *ᵥ uMinus - aMinusᵀ *ᵥ vMinus)) ⬝ᵥ
        vec2 (uPlus + vPlus) (aPlus *ᵥ uPlus - aPlusᵀ *ᵥ vPlus) =
      2 * (vMinus ⬝ᵥ ((aPlus - aMinus) *ᵥ uPlus) + vPlus ⬝ᵥ ((aPlus - aMinus) *ᵥ uMinus)) := by
  rw [cgBlock_mulVec_potentials aPlus hPlus, cgBlock_mulVec_potentials aMinus hMinus]
  simp only [vec2_eq_sumElim, sumElim_dotProduct_sumElim, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, sub_mulVec]
  rw [dotProduct_comm (aPlus *ᵥ uPlus) uMinus, dotProduct_comm (aPlus *ᵥ uPlus) vMinus,
    dotProduct_comm (aPlusᵀ *ᵥ vPlus) uMinus, dotProduct_comm (aPlusᵀ *ᵥ vPlus) vMinus,
    dotProduct_comm (aMinus *ᵥ uMinus) uPlus, dotProduct_comm (aMinus *ᵥ uMinus) vPlus,
    dotProduct_comm (aMinusᵀ *ᵥ vMinus) uPlus, dotProduct_comm (aMinusᵀ *ᵥ vMinus) vPlus]
  simp only [dot_mulVec_transpose]
  ring

end IsotropicDrift.Foundations.GaugeSens
