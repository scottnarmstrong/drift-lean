/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.BallVolume
public import PDEFoundation.Sobolev.H1.Affine

/-!
# Round annuli and their energy scaling

Geometry and affine transport for the annular Poincaré estimates in the annular Poincaré estimates,
in particular Section 7 of an earlier version of the paper (the shell with radii (2t,3t)).
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations

open PDE

/-- The open region between concentric round spheres. -/
@[expose] def roundAnnulus {d : ℕ} (z : Vec d) (r R : ℝ) : Set (Vec d) :=
  euclideanBall z R \ euclideanClosedBall z r

/-- Membership expressed in terms of Euclidean distance. -/
theorem mem_roundAnnulus {d : ℕ} {z x : Vec d} {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R) :
    x ∈ roundAnnulus z r R ↔
      r < vecEuclideanNorm (x - z) ∧ vecEuclideanNorm (x - z) < R := by
  simp only [roundAnnulus, mem_sdiff, mem_euclideanBall_iff_vecEuclideanNorm_lt hR,
    mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr, not_le, and_comm]

/-- Round annuli are open. -/
theorem isOpen_roundAnnulus {d : ℕ} (z : Vec d) (r R : ℝ) :
    IsOpen (roundAnnulus z r R) :=
  (isOpen_euclideanBall z R).sdiff (isClosed_euclideanClosedBall z r)

/-- The round annulus has finite volume. -/
theorem volume_roundAnnulus_lt_top {d : ℕ} (z : Vec d) (r : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume (roundAnnulus z r R) < ∞ :=
  (measure_mono Set.sdiff_subset).trans_lt (volume_euclideanBall_ne_top z hR).lt_top

/-- In positive dimension a round annulus with strict radial bounds has positive volume. -/
theorem volume_roundAnnulus_pos {d : ℕ} (hd : 0 < d) (z : Vec d) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) : 0 < volume (roundAnnulus z r R) := by
  let i : Fin d := ⟨0, hd⟩
  let m := (r + R) / 2
  have hrm : r < m := by dsimp [m]; linarith
  have hmR : m < R := by dsimp [m]; linarith
  have hx : z + m • basisVec i ∈ roundAnnulus z r R := by
    rw [mem_roundAnnulus hr (hr.trans_lt hrR), add_comm z, add_sub_cancel_right,
      vecEuclideanNorm_smul, vecEuclideanNorm_basisVec, abs_of_pos (hr.trans_lt hrm),
      mul_one]
    exact ⟨hrm, hmR⟩
  exact (isOpen_roundAnnulus z r R).measure_pos _ ⟨_, hx⟩

/-- Translation of the centre transports the annulus. -/
theorem translateSet_roundAnnulus {d : ℕ} (w z : Vec d) (r R : ℝ) :
    translateSet w (roundAnnulus z r R) = roundAnnulus (z + w) r R := by
  ext x
  rw [mem_translateSet_iff_sub_mem]
  have h := euclideanSqDist_add_right (x - w) z w
  rw [sub_add_cancel] at h
  change (_ < R ^ 2 ∧ ¬ _ ≤ r ^ 2) ↔
    (euclideanSqDist x (z + w) < R ^ 2 ∧ ¬ euclideanSqDist x (z + w) ≤ r ^ 2)
  rw [h]

/-- The radii and centre of a round annulus scale by the same positive factor. -/
theorem smul_roundAnnulus {d : ℕ} {a : ℝ} (ha : 0 < a) (z : Vec d) (r R : ℝ) :
    a • roundAnnulus z r R = roundAnnulus (a • z) (a * r) (a * R) := by
  have hmem (x : Vec d) :
      a • x ∈ roundAnnulus (a • z) (a * r) (a * R) ↔ x ∈ roundAnnulus z r R := by
    change (euclideanSqDist (a • x) (a • z) < (a * R) ^ 2 ∧
      ¬ euclideanSqDist (a • x) (a • z) ≤ (a * r) ^ 2) ↔
      (euclideanSqDist x z < R ^ 2 ∧ ¬ euclideanSqDist x z ≤ r ^ 2)
    rw [euclideanSqDist_smul_smul, mul_pow, mul_pow,
      mul_lt_mul_iff_of_pos_left (sq_pos_of_pos ha),
      mul_le_mul_iff_of_pos_left (sq_pos_of_pos ha)]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hmem y).2 hy
  · intro hx
    have heq : a • (a⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    refine ⟨a⁻¹ • x, (hmem _).1 ?_, heq⟩
    rwa [heq]

/-- Every positive-radius annulus is a translated dilation of the annulus
whose inner radius is one and whose outer radius is the radius ratio. -/
theorem roundAnnulus_eq_translate_dilate {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    roundAnnulus z r R = translateSet z (r • roundAnnulus (0 : Vec d) 1 (R / r)) := by
  have hR : r * (R / r) = R := by field_simp
  rw [smul_roundAnnulus hr, smul_zero, mul_one, hR,
    translateSet_roundAnnulus, zero_add]

end IsotropicDrift.Foundations
