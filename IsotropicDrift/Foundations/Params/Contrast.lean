/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Foundations.LABlocks.OpNorm
import IsotropicDrift.Foundations.LABlocks.NormSubOne

/-!
# Order and contrast in Appendix A

The section thresholds are selected before the dimensional constants that use them.
-/

public section

open scoped MatrixOrder
open Matrix

namespace IsotropicDrift.DimensionalConstants

variable {d : ℕ} (K : DimensionalConstants d)

/-- The displayed lower bounds on the Section 8 separation threshold, Appendix A. -/
theorem exists_separation_threshold (d : ℕ) (Rmin : ℝ) :
    ∃ RStar : ℝ, Rmin ≤ RStar ∧ 10 ^ 12 * ((d : ℝ) + 1) ^ 4 ≤ RStar ∧
      6 * cRad d * Construction.cAttach d + 2 ≤ RStar :=
  ⟨max Rmin (max _ _), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- The contrast allowance may be chosen after the three thresholds, Appendix A. -/
theorem exists_contrast_allowance {cStar c₂ C₁ : ℝ}
    (hStar : 0 < cStar) (h₂ : 0 < c₂) (h₁ : 0 < C₁) :
    ∃ cEff : ℝ, 0 < cEff ∧ cEff ≤ 1 / 16 ∧
      cEff ≤ min cStar (min (c₂ / 4) ((96 * C₁) ^ (-1 / 2 : ℝ))) := by
  let c := min cStar (min (c₂ / 4) ((96 * C₁) ^ (-1 / 2 : ℝ)))
  exact ⟨min (1 / 16) c, lt_min (by norm_num)
    (lt_min hStar (lt_min (by positivity) (by positivity))), min_le_left _ _, min_le_right _ _⟩

/-- The two scalar consequences of the contrast allowance in Appendix A. -/
theorem contrast_threshold_bounds {cStar c₂ C₁ : ℝ} (h₁ : 0 < C₁)
    (he : K.cEff ≤ min cStar (min (c₂ / 4) ((96 * C₁) ^ (-1 / 2 : ℝ)))) :
    K.c0 ≤ min (K.cEff ^ 2 / 4) ((32 * C₁)⁻¹) ∧
      2 * Real.sqrt K.c0 ≤ K.cEff / 4 ∧ K.cEff / 4 ≤ c₂ / 16 := by
  have h2 := (he.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h3 := (he.trans (min_le_right _ _)).trans (min_le_right _ _)
  have h96 : 0 < 96 * C₁ := by positivity
  have hsq := pow_le_pow_left₀ K.cEff_pos.le h3 2
  have hpow : ((96 * C₁) ^ (-1 / 2 : ℝ)) ^ (2 : ℕ) = (96 * C₁)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul h96.le, show (-1 / 2 : ℝ) * 2 = -1 by norm_num,
      Real.rpow_neg_one]
  rw [hpow] at hsq
  have hd : (96 * C₁)⁻¹ ≤ (32 * C₁)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith only [h₁])
  have hdiv : K.cEff ^ 2 / 64 ≤ K.cEff ^ 2 := div_le_self (sq_nonneg _) (by norm_num)
  refine ⟨le_min (K.c0_le_cEff.trans ?_) (K.c0_le_cEff.trans (hdiv.trans (hsq.trans hd))), ?_, ?_⟩
  · linarith only [sq_nonneg K.cEff]
  · have h := Real.sqrt_le_sqrt K.c0_le_cEff
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq K.cEff_pos.le, show Real.sqrt 64 = 8 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    linarith only [h]
  · linarith only [h2]

/-- Small contrast with the identity from `e.ellipticity.sk`, Appendix A. -/
theorem norm_sub_one_le_of_contrast {a : PDE.Mat d} {Λ : ℝ}
    (hΛ : Λ ≤ 1 + K.c0) (hs : 1 ≤ PDE.symmPart a)
    (hu : PDE.symmPart a + (PDE.skewPart a)ᵀ * (PDE.symmPart a)⁻¹ * PDE.skewPart a ≤ Λ • 1) :
    Foundations.MatOpNormLE (a - 1) (2 * Real.sqrt K.c0) := by
  apply Foundations.norm_sub_one_le K.c0_pos.le (K.c0_le.trans (by norm_num)) hs (hu.trans ?_)
  rw [Matrix.le_iff]
  rw [← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hΛ)

/-- Relative small contrast about `σ I` at the rough estimate, Appendix A. -/
theorem rough_contrast {a b : PDE.Mat d} {σ c₂ : ℝ}
    (h₂ : 4 * K.cEff ≤ c₂) (hσ : |σ - 1| ≤ 2 * K.cEff)
    (ha : Foundations.MatOpNormLE (a - 1) K.cEff) (hb : b = σ • 1 ∨ b = a) :
    Foundations.MatOpNormLE (b - σ • 1) (3 * K.cEff) ∧
      3 * K.cEff ≤ c₂ * (1 - 2 * K.cEff) ∧ c₂ * (1 - 2 * K.cEff) ≤ c₂ * σ := by
  have hc : 0 ≤ c₂ := by linarith only [h₂, K.cEff_pos]
  have hσ' : 1 - 2 * K.cEff ≤ σ := by
    have h := (abs_le.mp hσ).1
    linarith only [h]
  have hquarter : (3 / 4 : ℝ) ≤ 1 - 2 * K.cEff := by linarith only [K.cEff_le]
  have hrel : 3 * K.cEff ≤ c₂ * (1 - 2 * K.cEff) := by
    have h := mul_le_mul_of_nonneg_left hquarter hc
    linarith only [h, h₂]
  refine ⟨?_, hrel, mul_le_mul_of_nonneg_left hσ' hc⟩
  intro x
  have hx : 0 ≤ PDE.vecEuclideanNorm x := Foundations.euclNorm_nonneg x
  rcases hb with hb | hb
  · subst b
    change PDE.vecEuclideanNorm ((σ • (1 : PDE.Mat d) - σ • 1) *ᵥ x) ≤ _
    rw [sub_self, zero_mulVec]
    have hz : PDE.vecEuclideanNorm (0 : PDE.Vec d) = 0 := by
      change Foundations.euclNorm (0 : PDE.Vec d) = 0
      simp [Foundations.euclNorm]
    rw [hz]
    exact mul_nonneg (show 0 ≤ 3 * K.cEff by positivity [K.cEff_pos]) hx
  · subst b
    have he : (a - σ • 1) *ᵥ x = (a - 1) *ᵥ x + (1 - σ) • x := by
      have h : a - σ • 1 = a - 1 + (1 - σ) • (1 : PDE.Mat d) := by module
      rw [h, add_mulVec, smul_mulVec, one_mulVec]
    change PDE.vecEuclideanNorm ((a - σ • 1) *ᵥ x) ≤ _
    rw [he]
    refine (PDE.vecEuclideanNorm_add_le _ _).trans ?_
    rw [PDE.vecEuclideanNorm_smul, abs_sub_comm]
    have h := mul_le_mul_of_nonneg_right hσ hx
    have hh := ha x
    change PDE.vecEuclideanNorm ((a - 1) *ᵥ x) ≤ _ at hh
    linarith only [h, hh]

end IsotropicDrift.DimensionalConstants

end
