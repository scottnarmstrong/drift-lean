/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
public import IsotropicDrift.Foundations.CoarseGrainedPerm.OrthoEquiv
import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockConj
import PDEFoundation.Measure.LinearVolume

/-!
# Ellipticity is preserved by `c ↦ Rᵗ c(R ·) R`

The hypotheses of `EllipticOn` (measurability, boundedness, ellipticity with the same constants)
transfer to the orthogonally transported coefficient on `Rᵗ U`.
-/

@[expose] public section

open MeasureTheory Matrix PDE

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (Vec d)} {R : Matrix (Fin d) (Fin d) ℝ}

private theorem vecNormSq_mulVec (hR : Rᵀ * R = 1) (x : Vec d) :
    vecNormSq (R *ᵥ x) = vecNormSq x := by
  unfold vecNormSq
  rw [← vecDot_mulVec_transpose, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

private theorem vecEuclideanNorm_mulVec (hR : Rᵀ * R = 1) (x : Vec d) :
    vecEuclideanNorm (R *ᵥ x) = vecEuclideanNorm x := by
  unfold vecEuclideanNorm
  rw [vecNormSq_mulVec hR]

private theorem quasiMeasurePreserving (hR : Rᵀ * R = 1) (U : Set (Vec d)) :
    Measure.QuasiMeasurePreserving (fun y : Vec d => R *ᵥ y)
      (volume.restrict (orthoEquiv R hR '' U)) (volume.restrict U) := by
  have hset : (orthoEquiv R hR).symm '' (orthoEquiv R hR '' U) = U := by
    ext x; simp
  refine ⟨(orthoEquiv R hR).symm.continuous.measurable, ?_⟩
  have h := map_linearEquiv_volumeOn (orthoEquiv R hR).symm (orthoEquiv R hR '' U)
  rw [hset] at h
  change Measure.map (orthoEquiv R hR).symm _ ≪ _
  rw [h]
  exact Measure.smul_absolutelyContinuous

/-- Transport of `EllipticOn` (same constants). -/
theorem EllipticOn.orthogonal {c : Vec d → Mat d} {μ M : ℝ} (h : EllipticOn U c μ M)
    (hR : Rᵀ * R = 1) :
    EllipticOn (orthoEquiv R hR '' U) (fun x => Rᵀ * c (R *ᵥ x) * R) μ M := by
  have hq := quasiMeasurePreserving hR U
  refine ⟨?_, h.pos, ?_, ?_⟩
  · have h1 : AEStronglyMeasurable (fun x => c (R *ᵥ x)) (volume.restrict (orthoEquiv R hR '' U)) :=
      h.aestronglyMeasurable.comp_quasiMeasurePreserving hq
    have hcont : Continuous fun A : Mat d => Rᵀ * A * R := by fun_prop
    exact hcont.comp_aestronglyMeasurable h1
  · filter_upwards [hq.ae h.bound] with x hx ξ
    have : PDE.matVecMul (Rᵀ * c (R *ᵥ x) * R) ξ = Rᵀ *ᵥ (c (R *ᵥ x) *ᵥ (R *ᵥ ξ)) := by
      change (Rᵀ * c (R *ᵥ x) * R) *ᵥ ξ = _
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hR' : (Rᵀ)ᵀ * Rᵀ = 1 := by
      rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 hR
    rw [this, vecEuclideanNorm_mulVec hR', ← vecEuclideanNorm_mulVec hR ξ]
    exact hx (R *ᵥ ξ)
  · filter_upwards [hq.ae h.elliptic] with x hx ξ
    have e1 : PDE.matVecMul (PDE.symmPart (Rᵀ * c (R *ᵥ x) * R)) ξ =
        Rᵀ *ᵥ (PDE.symmPart (c (R *ᵥ x)) *ᵥ (R *ᵥ ξ)) := by
      change (PDE.symmPart (Rᵀ * c (R *ᵥ x) * R)) *ᵥ ξ = _
      rw [symmPart_conj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e1, vecDot_mulVec_transpose', ← vecNormSq_mulVec hR ξ]
    exact hx (R *ᵥ ξ)

end IsotropicDrift.Foundations
