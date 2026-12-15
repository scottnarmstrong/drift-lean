/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Deficit.FieldResponse
public import PDEFoundation.Ambient.EllipticNormalization
public import PDEFoundation.Sobolev.H1.MeanEnergyOperator
import IsotropicDrift.Foundations.CoarseGrainedMore.BlockMeasurable
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-! # Weighted gradients and currents

The two symmetric weights in Section 10
preserve spatial square integrability under qualitative coercivity and boundedness.
-/

public section

open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations.ContractionClaim

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}

private theorem sqrt_bounds (h : EllipticOn U c μ M) :
    ∀ᵐ x ∂volume.restrict U, ∀ v : PDE.Vec d,
      μ * PDE.vecEuclideanNorm v ^ 2 ≤
        PDE.vecEuclideanNorm (CFC.sqrt (PDE.symmPart (c x)) *ᵥ v) ^ 2 ∧
      PDE.vecEuclideanNorm (CFC.sqrt (PDE.symmPart (c x)) *ᵥ v) ≤
        Real.sqrt (max 0 M) * PDE.vecEuclideanNorm v := by
  filter_upwards [h.elliptic, h.bound, h.symmPart_posSemidef_ae] with x hl hu hs
  intro v
  constructor
  · rw [vecEuclideanNorm_sq_sqrt_mulVec hs, PDE.vecEuclideanNorm_sq]
    exact hl v
  · apply (pow_le_pow_iff_left₀ (PDE.vecEuclideanNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (PDE.vecEuclideanNorm_nonneg _))
      (by decide : (2 : ℕ) ≠ 0)).mp
    rw [vecEuclideanNorm_sq_sqrt_mulVec hs, mul_pow, Real.sq_sqrt (le_max_left _ _)]
    change PDE.vecDot v (PDE.matVecMul (PDE.symmPart (c x)) v) ≤ _
    rw [PDE.vecDot_symmPart_matVecMul]
    calc
      _ ≤ PDE.vecEuclideanNorm v * PDE.vecEuclideanNorm (PDE.matVecMul (c x) v) :=
        (le_abs_self _).trans (PDE.abs_vecDot_le_vecEuclideanNorm_mul _ _)
      _ ≤ PDE.vecEuclideanNorm v * (M * PDE.vecEuclideanNorm v) :=
        mul_le_mul_of_nonneg_left (hu v) (PDE.vecEuclideanNorm_nonneg v)
      _ = M * PDE.vecEuclideanNorm v ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

private theorem sqrt_isUnit_of_elliptic (h : EllipticOn U c μ M) :
    ∀ᵐ x ∂volume.restrict U, IsUnit (CFC.sqrt (PDE.symmPart (c x))) := by
  filter_upwards [h.elliptic, h.symmPart_posSemidef_ae] with x hx hs
  exact (CFC.isUnit_sqrt_iff _ hs.nonneg).2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_symmPart h.pos hx))

/-- The weighted gradient is square integrable on the domain. -/
theorem memVectorL2On_sqrt_symmPart_mulVec {G : PDE.Vec d → PDE.Vec d}
    (h : EllipticOn U c μ M) (hG : PDE.MemVectorL2On U G) :
    PDE.MemVectorL2On U (fun x => CFC.sqrt (PDE.symmPart (c x)) *ᵥ G x) := by
  have hmeas := CFC.measurable_sqrt.comp (measurable_symmPart (d := d))
  apply PDE.memVectorL2On_matVecMul_of_ae_operator_bound hG
    (fun i j => ((hmeas.eval_matrix (i := i) (j := j)).comp_aemeasurable
      h.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
    (Real.sqrt_nonneg (max 0 M))
  filter_upwards [sqrt_bounds h] with x hx v
  exact (hx v).2

/-- The inverse square root also preserves square integrability. -/
theorem memVectorL2On_ellipticNormalizer_mulVec {J : PDE.Vec d → PDE.Vec d}
    (h : EllipticOn U c μ M) (hJ : PDE.MemVectorL2On U J) :
    PDE.MemVectorL2On U (fun x => PDE.ellipticNormalizer (c x) *ᵥ J x) := by
  have hmeas : Measurable (PDE.ellipticNormalizer : PDE.Mat d → PDE.Mat d) :=
    measurable_matrix_inv.comp (CFC.measurable_sqrt.comp measurable_symmPart)
  apply PDE.memVectorL2On_matVecMul_of_ae_operator_bound hJ
    (fun i j => ((hmeas.eval_matrix (i := i) (j := j)).comp_aemeasurable
      h.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
    (inv_nonneg.mpr (Real.sqrt_nonneg μ))
  filter_upwards [sqrt_bounds h, sqrt_isUnit_of_elliptic h] with x hx hunit v
  let T := CFC.sqrt (PDE.symmPart (c x))
  change PDE.vecEuclideanNorm (T⁻¹ *ᵥ v) ≤ (Real.sqrt μ)⁻¹ * PDE.vecEuclideanNorm v
  have hT := (hx (T⁻¹ *ᵥ v)).1
  rw [mulVec_mulVec, mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).1 hunit),
    one_mulVec] at hT
  have hm := Real.sqrt_le_sqrt hT
  rw [Real.sqrt_mul h.pos.le, Real.sqrt_sq (PDE.vecEuclideanNorm_nonneg _),
    Real.sqrt_sq (PDE.vecEuclideanNorm_nonneg _)] at hm
  exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr h.pos)).2 hm

/-- Pairing a weighted current and a weighted gradient cancels the weights. -/
theorem ae_vecDot_ellipticNormalizer_sqrt {G J : PDE.Vec d → PDE.Vec d}
    (h : EllipticOn U c μ M) :
    ∀ᵐ x ∂volume.restrict U,
      PDE.vecDot (PDE.ellipticNormalizer (c x) *ᵥ J x)
        (CFC.sqrt (PDE.symmPart (c x)) *ᵥ G x) = PDE.vecDot (J x) (G x) := by
  filter_upwards [sqrt_isUnit_of_elliptic h, h.symmPart_posSemidef_ae] with x hunit hs
  let T := CFC.sqrt (PDE.symmPart (c x))
  have hT : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsym : Tᵀ = T := Matrix.isHermitian_iff_isSymm.mp hT.isHermitian
  change (T⁻¹ *ᵥ J x) ⬝ᵥ (T *ᵥ G x) = J x ⬝ᵥ G x
  rw [dotProduct_mulVec, ← mulVec_transpose, hsym, mulVec_mulVec,
    mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).1 hunit), one_mulVec]

end IsotropicDrift.Foundations.ContractionClaim

end
