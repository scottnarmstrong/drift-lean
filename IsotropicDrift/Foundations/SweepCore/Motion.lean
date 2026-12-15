/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Foundations.CoarseGrainedPerm.OrthoEquiv
import Homogenization.Geometry.SignedPermutation
import PDEFoundation.Analysis.Newtonian.Matrix.ChangeLinear

/-!
# Geometric action on the sweep data

The actions in Section 8 preserve volume, radius,
generation, and the affine combinations used by segment kernels.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d : ℕ} {O : Mat d}

private theorem transpose_mul_eq_one (hO : Homogenization.IsSignedPermutationMatrix O) :
    O.transpose * O = 1 := hO.transpose_mul_self

/-- The point action from Section 8 as a homeomorphism. -/
noncomputable def sweepMotion (hO : Homogenization.IsSignedPermutationMatrix O)
    (z : Fin d → ℤ) : Vec d ≃ₜ Vec d :=
  ((orthoEquiv O (transpose_mul_eq_one hO)).symm.toHomeomorph).trans
    (Homeomorph.addRight (latticePoint z))

/-- The homeomorphism represents the existing action on points. -/
theorem sweepMotion_apply (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)
    (x : Vec d) : sweepMotion hO z x = actPoint O z x := by
  unfold sweepMotion
  rfl

/-- The inverse action undoes the translation before applying the transposed matrix. -/
theorem sweepMotion_symm_apply (hO : Homogenization.IsSignedPermutationMatrix O)
    (z : Fin d → ℤ) (x : Vec d) :
    (sweepMotion hO z).symm x = matVecMul O.transpose (x - latticePoint z) := by
  rfl

/-- The sweep motions preserve Lebesgue measure. -/
theorem measurePreserving_sweepMotion (hO : Homogenization.IsSignedPermutationMatrix O)
    (z : Fin d → ℤ) : MeasurePreserving (sweepMotion hO z) volume volume :=
  (measurePreserving_add_right volume (latticePoint z)).comp
    (Homogenization.measurePreserving_matVecMul_signedPermutation hO)

/-- The linear part preserves the Euclidean dot product. -/
theorem vecDot_sweepMotion_linear (hO : Homogenization.IsSignedPermutationMatrix O) (x y : Vec d) :
    vecDot (matVecMul O x) (matVecMul O y) = vecDot x y := by
  rw [PDE.MatChange.vecDot_matVecMul_left, PDE.MatChange.matVecMul_matVecMul,
      transpose_mul_eq_one hO, PDE.MatChange.matVecMul_one]

/-- The linear part preserves Euclidean lengths. -/
theorem norm_sweepMotion_linear (hO : Homogenization.IsSignedPermutationMatrix O) (x : Vec d) :
    vecEuclideanNorm (matVecMul O x) = vecEuclideanNorm x := by
  unfold vecEuclideanNorm vecNormSq
  rw [vecDot_sweepMotion_linear hO]

/-- Differences commute with the linear part of the affine motion. -/
theorem sweepMotion_sub (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)
    (x y : Vec d) : sweepMotion hO z x - sweepMotion hO z y = matVecMul O (x - y) := by
  change matVecMul O x + latticePoint z - (matVecMul O y + latticePoint z) = _
  rw [add_sub_add_right_eq_sub]
  exact ((orthoEquiv O (transpose_mul_eq_one hO)).symm.map_sub x y).symm

/-- Affine combinations commute with the point action. -/
theorem sweepMotion_add_smul_sub (hO : Homogenization.IsSignedPermutationMatrix O)
    (z : Fin d → ℤ) (x y : Vec d) (t : ℝ) :
    sweepMotion hO z (x + t • (x - y)) =
      sweepMotion hO z x + t • (sweepMotion hO z x - sweepMotion hO z y) := by
  let L := (orthoEquiv O (transpose_mul_eq_one hO)).symm
  rw [sweepMotion_sub hO z]
  change L (x + t • (x - y)) + latticePoint z = L x + latticePoint z + t • L (x - y)
  rw [map_add, map_smul]
  abel

/-- The Euclidean balls from the paper are mapped to balls of the same radius. -/
theorem sweepMotion_image_eBall (hO : Homogenization.IsSignedPermutationMatrix O)
    (z : Fin d → ℤ) (x : Vec d) (R : ℝ) :
    sweepMotion hO z '' eBall x R = eBall (actPoint O z x) R := by
  let e := sweepMotion hO z
  have h (y : Vec d) : e y ∈ eBall (actPoint O z x) R ↔ y ∈ eBall x R := by
    change vecEuclideanNorm (e y - e x) < R ↔ vecEuclideanNorm (y - x) < R
    rw [sweepMotion_sub hO z, norm_sweepMotion_linear hO]
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h y).mpr hy
  · intro hy
    refine ⟨e.symm y, (h _).mp ?_, e.apply_symm_apply y⟩
    rwa [e.apply_symm_apply]

/-- A point moving with its vector field sees the action of the linear part. -/
theorem actVec_sweepMotion (hO : Homogenization.IsSignedPermutationMatrix O)
    (z : Fin d → ℤ) (F : Vec d → Vec d) (x : Vec d) :
    actVec O z F (sweepMotion hO z x) = matVecMul O (F x) := by
  unfold actVec
  rw [← sweepMotion_symm_apply hO z, Homeomorph.symm_apply_apply]

/-- A point moving with its matrix field sees conjugation by the matrix. -/
theorem actMat_sweepMotion (hO : Homogenization.IsSignedPermutationMatrix O)
    (z : Fin d → ℤ) (Q : Vec d → Mat d) (x : Vec d) :
    actMat O z Q (sweepMotion hO z x) = O * Q x * O.transpose := by
  unfold actMat
  rw [← sweepMotion_symm_apply hO z, Homeomorph.symm_apply_apply]

end IsotropicDrift.Foundations.SweepCore
