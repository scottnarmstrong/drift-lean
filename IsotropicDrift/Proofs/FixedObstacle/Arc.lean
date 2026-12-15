/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Foundations.GeomGram.Radial
import IsotropicDrift.Proofs.FixedObstacle.Sphere

/-!
# Tangential arcs on the common parent sphere

The arc remains on each parent sphere and enters a nearby ball (Section 7 of an earlier version).
-/

public section

namespace IsotropicDrift.Construction

open PDE Set IsotropicDrift.Foundations

variable {d : ℕ} {ι : Type*}

private theorem dot_smul (x y : Vec d) (r : ℝ) :
    vecDot x (r • y) = r * vecDot x y := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dot_sub (x y z : Vec d) :
    vecDot x (y - z) = vecDot x y - vecDot x z := by
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The correction
coefficient in the tangent parameterization, on the arc where the
tangent displacement is at most the sphere radius (Section 7 of an earlier version). -/
private noncomputable def arcCorrection (w : Vec d) (t : ℝ) : ℝ :=
  t ^ 2 / (1 + Real.sqrt (1 - t ^ 2 * vecNormSq w))

/-- The
displacement along the common-sphere arc from its base point. -/
@[expose] noncomputable def commonSphereArc (v w : Vec d) (t : ℝ) : Vec d :=
  t • v - (t ^ 2 / (1 + Real.sqrt (1 - t ^ 2 * vecNormSq w))) • w

private theorem arcCorrection_eq (w : Vec d) (t : ℝ) (ht : t ^ 2 * vecNormSq w ≤ 1) :
    2 * arcCorrection w t = t ^ 2 + (arcCorrection w t) ^ 2 * vecNormSq w := by
  let u := Real.sqrt (1 - t ^ 2 * vecNormSq w)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have huv : u ^ 2 = 1 - t ^ 2 * vecNormSq w := Real.sq_sqrt (sub_nonneg.mpr ht)
  have h₁ : 1 + u ≠ 0 := by linarith only [hu]
  change 2 * (t ^ 2 / (1 + u)) = t ^ 2 + (t ^ 2 / (1 + u)) ^ 2 * vecNormSq w
  field_simp [h₁]
  linear_combination -(t ^ 2) * huv

private theorem arcCorrection_bounds (w : Vec d) (t : ℝ) :
    0 ≤ arcCorrection w t ∧ arcCorrection w t ≤ t ^ 2 := by
  have h := Real.sqrt_nonneg (1 - t ^ 2 * vecNormSq w)
  unfold arcCorrection
  exact ⟨div_nonneg (sq_nonneg _) (by linarith only [h]),
    div_le_self (sq_nonneg _) (by linarith only [h])⟩

/-- An arc
with unit tangent perpendicular to the curvature vector and to each
parent normal stays on every full parent sphere (Section 7 of an earlier version). -/
theorem add_commonSphereArc_mem_spheres (parent : ι → LBall d) (hb : ∀ i, 0 < (parent i).radius)
    {p v w : Vec d} (hp : ∀ i, vecEuclideanNorm (p - (parent i).center) = (parent i).radius)
    (hv : vecEuclideanNorm v = 1) (hvw : vecDot v w = 0)
    (htan : ∀ i, vecDot (radialDir (parent i).center p) v = 0)
    (hnw : ∀ i, vecDot (radialDir (parent i).center p) w = (parent i).radius⁻¹)
    (t : ℝ) (ht : t ^ 2 * vecNormSq w ≤ 1) :
    ∀ i, vecEuclideanNorm (p + commonSphereArc v w t - (parent i).center) = (parent i).radius := by
  let F := arcCorrection w t
  have hF := arcCorrection_eq w t ht
  have hq : vecNormSq (commonSphereArc v w t) = 2 * F := by
    change vecNormSq (t • v - F • w) = _
    rw [sub_eq_add_neg, ← neg_smul, vecNormSq_add_expand,
      vecNormSq_smul, vecNormSq_smul, dot_smul, vecDot_comm (t • v) w, dot_smul,
      vecDot_comm w v, hvw, mul_zero, mul_zero, mul_zero, add_zero,
      ← vecEuclideanNorm_sq, hv, one_pow, mul_one, neg_sq]
    exact hF.symm
  intro i
  apply (add_norm_eq_radius_iff (parent i) (hb i) (hp i) _).mpr
  rw [hq]
  change vecDot (radialDir (parent i).center p) (t • v - F • w) = _
  rw [dot_sub, dot_smul, dot_smul, htan, hnw]
  field_simp
  ring

/-- The arc
deviates from the starting tangent by at most the squared tangent
displacement times the curvature norm (Section 7 of an earlier version). -/
theorem norm_commonSphereArc_sub_tangent_le (v w : Vec d) (t : ℝ) :
    vecEuclideanNorm (commonSphereArc v w t - t • v) ≤ t ^ 2 * vecEuclideanNorm w := by
  have hf := arcCorrection_bounds w t
  have he : commonSphereArc v w t - t • v = -(arcCorrection w t • w) := by
    unfold commonSphereArc arcCorrection
    abel
  rw [he, vecEuclideanNorm_neg, vecEuclideanNorm_smul, abs_of_nonneg hf.1]
  exact mul_le_mul_of_nonneg_right hf.2 (vecEuclideanNorm_nonneg _)

private theorem dot_add (x y z : Vec d) : vecDot x (y + z) = vecDot x y + vecDot x z := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Starting
in the indicated tangent direction, the common-sphere arc reaches the
interior of a nearby candidate sphere within the search budget
(Section 7 of an earlier version). This is the quantitative endpoint of the first-contact
argument. -/
theorem commonSphereArc_end_mem_other_ball (other : LBall d) (ho : 0 < other.radius)
    {q p v w : Vec d} (hq : vecEuclideanNorm (q - other.center) = other.radius) (hv : vecEuclideanNorm v = 1)
    {R : ℝ} (hR : 0 < R) (hclose : vecEuclideanNorm (p - q) ≤ 3 * R)
    (hproj : vecDot (radialDir other.center q) v ≤ -(99 / 100 : ℝ))
    (hbig : 1000 * R ≤ other.radius)
    (hsmall : (31 * R / 10) ^ 2 * vecEuclideanNorm w ≤ R / 1000) : p + commonSphereArc v w (31 * R / 10) ∈ other.ball := by
  let t := 31 * R / 10
  let y := commonSphereArc v w t
  let e := (p - q) + y
  let n := radialDir other.center q
  have hn : vecEuclideanNorm n = 1 := norm_radialDir_of_norm_eq ho hq
  have herror : vecEuclideanNorm (y - t • v) ≤ R / 1000 :=
    (norm_commonSphereArc_sub_tangent_le v w t).trans hsmall
  have htpos : 0 < t := by unfold t; linarith only [hR]
  have hdot₀ : vecDot n (p - q) ≤ 3 * R := by
    have h := abs_vecDot_le_vecEuclideanNorm_mul n (p - q)
    rw [hn, one_mul] at h
    exact (le_abs_self _).trans (h.trans hclose)
  have hdot₁ : vecDot n (y - t • v) ≤ R / 1000 := by
    have h := abs_vecDot_le_vecEuclideanNorm_mul n (y - t • v)
    rw [hn, one_mul] at h
    exact (le_abs_self _).trans (h.trans herror)
  have hdotₑ : vecDot n e ≤ -R / 20 := by
    have h := mul_le_mul_of_nonneg_left hproj htpos.le
    change t * vecDot n v ≤ t * (-(99 / 100 : ℝ)) at h
    have he : e = ((p - q) + t • v) + (y - t • v) := by unfold e; abel
    rw [he, dot_add, dot_add, dot_smul]
    have htEq : t = 31 * R / 10 := rfl
    linarith only [hdot₀, hdot₁, h, hR, htEq]
  have hy : vecEuclideanNorm y ≤ t + R / 1000 := by
    have he : y = t • v + (y - t • v) := by abel
    conv_lhs => rw [he]
    have h := vecEuclideanNorm_add_le (t • v) (y - t • v)
    rw [vecEuclideanNorm_smul, abs_of_pos htpos, hv, mul_one] at h
    exact h.trans (add_le_add_right herror _)
  have heNorm : vecEuclideanNorm e ≤ 7 * R := by
    have h := vecEuclideanNorm_add_le (p - q) y
    change vecEuclideanNorm e ≤ _ at h
    unfold t at hy
    linarith only [h, hclose, hy, hR]
  change vecEuclideanNorm (p + y - other.center) < other.radius
  rw [← sq_lt_sq₀ (vecEuclideanNorm_nonneg _) ho.le, vecEuclideanNorm_sq]
  have heq : p + y - other.center = (q - other.center) + e := by unfold e; abel
  have hdot : vecDot (q - other.center) e = other.radius * vecDot n e := by
    unfold n
    rw [radialDir_eq_of_norm_eq hq]
    rw [vecDot_comm (_ • _) e, dot_smul, ← mul_assoc,
      mul_inv_cancel₀ ho.ne', one_mul, vecDot_comm e]
  have hqSq : vecNormSq (q - other.center) = other.radius ^ 2 := by
    rw [← vecEuclideanNorm_sq, hq]
  have h₂ := pow_le_pow_left₀ (vecEuclideanNorm_nonneg e) heNorm 2
  have hR₂ := mul_le_mul_of_nonneg_right hbig hR.le
  have hprod := mul_le_mul_of_nonneg_left hdotₑ ho.le
  rw [heq, vecNormSq_add_expand, hqSq, hdot, ← vecEuclideanNorm_sq]
  nlinarith only [h₂, hR₂, hprod, sq_pos_of_pos hR]

end IsotropicDrift.Construction
