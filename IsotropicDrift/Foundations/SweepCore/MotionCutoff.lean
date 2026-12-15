/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.MotionFields
public import IsotropicDrift.Foundations.SweepCore.CollarData
public import IsotropicDrift.Foundations.NewtonGreen.Mollifier
public import IsotropicDrift.Foundations.Bogovskii.RoundKernelScale

/-!
# Transport of radial cutoffs and densities

The cutoff source and radial density in Section 8 are
unchanged at corresponding points of the moved solve ball.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction DeRham Bogovskii NewtonGreen

variable {d : ℕ} {O : Mat d} (hO : Homogenization.IsSignedPermutationMatrix O)
variable (z : Fin d → ℤ)

local notation "T" => sweepMotion hO z

/-- The linear derivative of the point action, applied to any vector. -/
theorem fderiv_sweepMotion_apply (x v : Vec d) :
    fderiv ℝ T x v = matVecMul O v := by
  have hOO : O.transpose * O = 1 := hO.transpose_mul_self
  let L : Vec d →L[ℝ] Vec d := (orthoEquiv O hOO).symm.toContinuousLinearMap
  have hT : (fun y => L y + latticePoint z) = T := by
    funext y
    rw [sweepMotion_apply hO z]
    rfl
  have h := (L.hasFDerivAt (x := x)).add_const (latticePoint z)
  rw [hT] at h
  rw [h.fderiv]
  rfl

/-- The point action is smooth. -/
theorem contDiff_sweepMotion : ContDiff ℝ (⊤ : ℕ∞) T := by
  have hOO : O.transpose * O = 1 := hO.transpose_mul_self
  let L : Vec d →L[ℝ] Vec d := (orthoEquiv O hOO).symm.toContinuousLinearMap
  have hT : (fun y => L y + latticePoint z) = T := by
    funext y
    rw [sweepMotion_apply hO z]
    rfl
  rw [← hT]
  exact L.contDiff.add contDiff_const

/-- The squared Euclidean distance is invariant under the point action. -/
theorem euclideanSqDist_sweepMotion (x y : Vec d) :
    euclideanSqDist (T x) (T y) = euclideanSqDist x y := by
  unfold euclideanSqDist
  rw [sweepMotion_sub hO z, ← vecEuclideanNorm_sq, norm_sweepMotion_linear hO, vecEuclideanNorm_sq]

/-- The cutoff used in the solve collar is invariant at corresponding points. -/
theorem sweepCollar_sweepMotion (c : Vec d) (b R : ℝ) (x : Vec d) :
    sweepCollar (T c) b R (T x) = sweepCollar c b R x := by
  unfold sweepCollar canonicalBallCutoff
  simp only [Function.comp_apply, ballCutoffArgument]
  rw [euclideanSqDist_sweepMotion hO z]

private theorem cutoffDivergence_fderiv (η : Vec d → ℝ) (F : Vec d → Vec d) (x : Vec d) :
    cutoffDivergence η F x = fderiv ℝ η x (F x) := by
  conv_rhs => rw [← sum_smul_basisVec (F x), map_sum]
  simp only [cutoffDivergence, map_smul, smul_eq_mul]

/-- The scalar source of the moved cutoff is the transported source. -/
theorem cutoffDivergence_sweepMotion (c : Vec d) {b R : ℝ} (hb : 0 < b) (hR : b < R)
    (F : Vec d → Vec d) :
    cutoffDivergence (sweepCollar (T c) b R) (actVec O z F) =
      actScalar O z (cutoffDivergence (sweepCollar c b R) F) := by
  have he : sweepCollar (T c) b R ∘ T = sweepCollar c b R :=
    funext (sweepCollar_sweepMotion hO z c b R)
  funext y
  obtain ⟨x, rfl⟩ := (T).surjective y
  have hη := (sweepCollar_spec (T c) hb hR).1
  have hm := (contDiff_sweepMotion hO z).differentiable (by simp)
  have hc := fderiv_comp x (hη.differentiable (by simp) (T x)) (hm x)
  rw [he] at hc
  rw [actScalar_sweepMotion hO z, cutoffDivergence_fderiv, cutoffDivergence_fderiv,
    actVec_sweepMotion hO z, hc, ContinuousLinearMap.comp_apply, fderiv_sweepMotion_apply hO z]

/-- The scaled radial density is invariant at corresponding points. -/
theorem sweepRadialDensity_sweepMotion (c : Vec d) (R : ℝ) (y : Vec d) :
    scaledRoundDensity (T c) R (radialMollifier (d := d) (1 / 8)) (T y) =
      scaledRoundDensity c R (radialMollifier (d := d) (1 / 8)) y := by
  unfold scaledRoundDensity radialMollifier
  rw [sweepMotion_sub hO z, vecNormSq_smul, vecNormSq_smul]
  unfold vecNormSq
  rw [vecDot_sweepMotion_linear hO]

end IsotropicDrift.Foundations.SweepCore
