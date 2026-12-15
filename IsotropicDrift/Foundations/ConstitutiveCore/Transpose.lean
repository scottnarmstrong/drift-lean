/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.CoarseGrainedMore.Excess
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.Deficit.FieldResponse
import IsotropicDrift.Foundations.RoughGradient.Algebra

/-!
# Transposition in the constitutive comparison

The paper, Section 11.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Foundations.ConstitutiveCore

open IsotropicDrift.Construction

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}

private theorem isCGData_transpose (h : IsCGData U c) :
    IsCGData U (fun x => (c x).transpose) := by
  obtain ⟨ho, hb, hm, ⟨M, hM⟩, μ, hμ, hc⟩ := h
  refine ⟨ho, hb, continuous_id.matrix_transpose.comp_aestronglyMeasurable hm,
    ⟨max M 0, ?_⟩, μ, hμ, ?_⟩
  · filter_upwards [hM] with x hx
    exact RoughGradient.vecEuclideanNorm_matVecMul_transpose_le (le_max_right M 0)
      (fun ξ => (hx ξ).trans (mul_le_mul_of_nonneg_right (le_max_left M 0)
        (PDE.vecEuclideanNorm_nonneg ξ)))
  · simpa only [symmPart_transpose_eq] using hc

private theorem excessAtMost_transpose {σ e : ℝ} (h : ExcessAtMost U c σ e) :
    ExcessAtMost U (fun x => (c x).transpose) σ e := by
  obtain ⟨hdata, A, hA, he⟩ := h
  exact ⟨isCGData_transpose hdata, _,
    (isCoarseGrainedMatrix_iff_isCoarseGrained _).mpr
      ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hA).transpose,
    (matrixExcess_conj_reflection A σ).le.trans he⟩

private theorem faceModified_transpose (K : DimensionalConstants d) (H : Set (Label d))
    (Q : Set (PDE.Vec d)) (σ : ℝ) :
    faceModified K H Q σ (fun x => (c x).transpose) =
      fun x => (faceModified K H Q σ c x).transpose := by
  classical
  funext x
  unfold faceModified
  split <;> simp only [Matrix.transpose_smul, Matrix.transpose_one]

/-- The hypotheses of the constitutive estimate are invariant under transposition
(Section 11). -/
theorem constitutiveHyp_transpose {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)}
    {xU : PDE.Vec d} {LU l σ lamS eS : ℝ} {Z : Set (PDE.Vec d)}
    (h : ConstitutiveHyp p N H xU LU l σ lamS eS c Z) :
    ConstitutiveHyp p N H xU LU l σ lamS eS (fun x => (c x).transpose) Z := by
  obtain ⟨hl, hLU, hσ, hσ', hlam, hlam', he, he', hH, hu, hmeas,
    ⟨M, hM⟩, hcoercive, hclose, hZ, hcubes⟩ := h
  refine ⟨hl, hLU, hσ, hσ', hlam, hlam', he, he', hH, hu,
    continuous_id.matrix_transpose.comp_aestronglyMeasurable hmeas,
    ⟨max M 0, ?_⟩, ?_, ?_, hZ, ?_⟩
  · filter_upwards [hM] with x hx
    exact RoughGradient.vecEuclideanNorm_matVecMul_transpose_le (le_max_right M 0)
      (fun ξ => (hx ξ).trans (mul_le_mul_of_nonneg_right (le_max_left M 0)
        (PDE.vecEuclideanNorm_nonneg ξ)))
  · simpa only [symmPart_transpose_eq] using hcoercive
  · filter_upwards [hclose] with x hx
    have hδ : 0 ≤ 2 * p.K.cEff := mul_nonneg (by norm_num) p.K.cEff_pos.le
    have ht := RoughGradient.vecEuclideanNorm_matVecMul_transpose_le hδ hx
    simpa only [OpNormLe, Matrix.transpose_sub, Matrix.transpose_one] using ht
  · intro y hyU hyZ hyDist
    obtain ⟨hfloor, hexcess⟩ := hcubes y hyU hyZ hyDist
    refine ⟨?_, ?_⟩
    · simpa only [symmPart_transpose_eq] using hfloor
    · rw [faceModified_transpose]
      exact excessAtMost_transpose hexcess

end IsotropicDrift.Foundations.ConstitutiveCore
