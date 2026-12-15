/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.ConvexDomain
public import PDEFoundation.Geometry.AxisBox
public import PDEFoundation.Geometry.EuclideanBall
public import PDEFoundation.Sobolev.W1p.Basic
import PDEFoundation.Sobolev.W1p.EuclideanGradient
public import PDEFoundation.Measure.NormalizedLp
import PDEFoundation.Measure.AxisBoxVolume
import PDEFoundation.Measure.BallVolume

/-! # Cubes, balls and the volume-normalized norm

Geometric facts about `IsotropicDrift.cube` and Euclidean balls, used to put the
Poincaré, Sobolev and Morrey estimates of EllipticRegularity into the paper's
normalization.
-/

public section

namespace IsotropicDrift.Foundations.PoincareForms

open PDE MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The cube of side `R` is the centred axis cube of half-side `R / 2`. -/
theorem cube_eq_centeredAxisCube (x : Vec d) (R : ℝ) :
    cube x R = centeredAxisCube x (R / 2) := rfl

/-- The paper's cube is the open supremum-norm ball of radius half the side length. -/
theorem cube_eq_metric_ball (x : Vec d) {R : ℝ} (hR : 0 < R) :
    cube x R = Metric.ball x (R / 2) :=
  centeredAxisCube_eq_metric_ball x (half_pos hR)

theorem isOpenBoundedConvexDomain_cube (x : Vec d) (R : ℝ) :
    IsOpenBoundedConvexDomain (cube x R) :=
  isOpenBoundedConvexDomain_centeredAxisCube x (R / 2)

theorem isOpen_cube (x : Vec d) (R : ℝ) : IsOpen (cube x R) :=
  (isOpenBoundedConvexDomain_cube x R).isOpen

theorem volume_cube (x : Vec d) {R : ℝ} (hR : 0 < R) :
    volume (cube x R) = ENNReal.ofReal (R ^ d) := by
  rw [cube_eq_centeredAxisCube, volume_centeredAxisCube x (half_pos hR).le,
    mul_div_cancel₀ _ two_ne_zero]

theorem volume_cube_pos (x : Vec d) {R : ℝ} (hR : 0 < R) : 0 < volume (cube x R) := by
  rw [volume_cube x hR]
  exact ENNReal.ofReal_pos.mpr (pow_pos hR d)

theorem volume_cube_lt_top (x : Vec d) {R : ℝ} (hR : 0 < R) : volume (cube x R) < ∞ := by
  rw [volume_cube x hR]
  exact ENNReal.ofReal_lt_top

theorem center_mem_cube (x : Vec d) {R : ℝ} (hR : 0 < R) : x ∈ cube x R := by
  rw [cube_eq_metric_ball x hR]
  exact Metric.mem_ball_self (half_pos hR)

/-- The Euclidean diameter of a cube of side `R` is at most `√d R`. -/
theorem hasEuclideanDiameterLE_cube (x : Vec d) {R : ℝ} (hR : 0 < R) :
    HasEuclideanDiameterLE (cube x R) (Real.sqrt d * R) := by
  intro y hy z hz
  rw [cube_eq_metric_ball x hR, Metric.mem_ball] at hy hz
  have h : ‖y - z‖ ≤ R := by
    rw [← dist_eq_norm]
    have := dist_triangle_right y z x
    linarith only [this, hy, hz]
  exact (vecEuclideanNorm_le_sqrt_natCast_mul_norm (y - z)).trans
    (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

/-- The Euclidean diameter of a ball of radius `r` is at most `2 r`. -/
theorem hasEuclideanDiameterLE_euclideanBall (x : Vec d) {r : ℝ} (hr : 0 < r) :
    HasEuclideanDiameterLE (euclideanBall x r) (2 * r) := by
  intro y hy z hz
  have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hy
  have hz' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hz
  have h := vecEuclideanNorm_add_le (y - x) (x - z)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm x z] at h
  linarith only [h, hy', hz']

theorem volume_euclideanBall_pos' (x : Vec d) {r : ℝ} (hr : 0 < r) :
    0 < volume (euclideanBall x r) :=
  (isOpen_euclideanBall x r).measure_pos _ ⟨x, center_mem_euclideanBall x hr⟩

theorem volume_euclideanBall_lt_top' (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (euclideanBall x r) < ∞ :=
  (ENNReal.toReal_pos_iff.mp (volume_euclideanBall_toReal_pos x hr)).2

/-- The paper's underlined norm is the normalized norm of `PDEFoundation`. -/
theorem avgLpNorm_eq_eLpMeanNormOn (p : ℝ≥0∞) (U : Set (Vec d)) (v : Vec d → ℝ) :
    avgLpNorm p U v = eLpMeanNormOn U p v := rfl

/-- Conversion between the underlined norm and the plain norm. -/
theorem avgLpNorm_eq_mul_eLpNorm (p : ℝ≥0∞) {U : Set (Vec d)} (htop : volume U ≠ ∞)
    (v : Vec d → ℝ) :
    avgLpNorm p U v = (volume U)⁻¹ ^ (1 / p).toReal * eLpNorm v p (volume.restrict U) := by
  rw [avgLpNorm, eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr htop), smul_eq_mul]

/-- On a set of positive finite volume the underlined norms increase with the exponent. -/
theorem avgLpNorm_mono_exponent {p q : ℝ≥0∞} (hpq : p ≤ q) {U : Set (Vec d)}
    (hpos : 0 < volume U) (htop : volume U < ∞) (v : Vec d → ℝ) :
    avgLpNorm p U v ≤ avgLpNorm q U v := by
  have : IsProbabilityMeasure ((volume U)⁻¹ • volume.restrict U) :=
    isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hpos htop
  exact eLpNorm_le_eLpNorm_of_exponent_le hpq

/-- A comparison of plain norms with equal exponents on both sides passes to
underlined norms. -/
theorem avgLpNorm_le_mul_of_eLpNorm_le {p : ℝ≥0∞} {U : Set (Vec d)} (htop : volume U ≠ ∞)
    {f g : Vec d → ℝ} {C : ℝ≥0∞}
    (h : eLpNorm f p (volume.restrict U) ≤ C * eLpNorm g p (volume.restrict U)) :
    avgLpNorm p U f ≤ C * avgLpNorm p U g := by
  rw [avgLpNorm_eq_mul_eLpNorm p htop, avgLpNorm_eq_mul_eLpNorm p htop, mul_left_comm]
  exact mul_le_mul_right h _

/-- The Euclidean norm of a weak gradient is a.e. strongly measurable. -/
theorem aestronglyMeasurable_vecEuclideanNorm_grad {U : Set (Vec d)} {p : ℝ≥0∞}
    (u : W1pFunction U p) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (u.grad x)) (volume.restrict U) :=
  u.gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable

end IsotropicDrift.Foundations.PoincareForms

end
