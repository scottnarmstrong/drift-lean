/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomGram.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Older sphere normals in the exterior Poincaré proof

Normal of a large retained ball and a tangent parent at the observation
center (Section 8 of an earlier version).
-/

public section

open PDE Set IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The law of cosines at the observation center for the two full
spheres, using the actual incidence of the smaller sphere's center. -/
theorem abs_radialNormal_dot_le_of_incidence
    {z p q : Vec d} {a b ℓ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hℓ : 0 ≤ ℓ) (hℓa : ℓ ≤ a / 4)
    (hp : |vecEuclideanNorm (z - p) - a| ≤ ℓ)
    (hq : |vecEuclideanNorm (z - q) - b| ≤ ℓ)
    (hparent : vecEuclideanNorm (p - q) = b) :
    |vecDot ((vecEuclideanNorm (z - p))⁻¹ • (z - p))
      ((vecEuclideanNorm (z - q))⁻¹ • (z - q))| ≤ 2 * (a / b) + 4 * (ℓ / a) := by
  let x := z - p
  let y := z - q
  let u := vecEuclideanNorm x
  let v := vecEuclideanNorm y
  have hb := ha.trans_le hab
  obtain ⟨hpu, hpu'⟩ := abs_le.mp hp
  obtain ⟨hpv, hpv'⟩ := abs_le.mp hq
  change -ℓ ≤ u - a at hpu
  change u - a ≤ ℓ at hpu'
  change -ℓ ≤ v - b at hpv
  change v - b ≤ ℓ at hpv'
  have hu : 0 < u := by linarith only [ha, hℓa, hpu]
  have hv : 0 < v := by linarith only [ha, hab, hℓa, hpv]
  have hcos : 2 * vecDot x y = u ^ 2 + v ^ 2 - b ^ 2 := by
    have he : y + -x = p - q := by dsimp only [x, y]; abel
    have h := vecNormSq_add_expand y (-x)
    rw [he, ← vecEuclideanNorm_sq, hparent, ← vecEuclideanNorm_sq y,
      ← vecEuclideanNorm_sq (-x), vecEuclideanNorm_neg] at h
    have hdot : vecDot y (-x) = -vecDot x y := by
      rw [vecDot_comm y]
      simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    change b ^ 2 = v ^ 2 + 2 * vecDot y (-x) + u ^ 2 at h
    rw [hdot] at h
    linarith only [h]
  have hN : |v ^ 2 - b ^ 2| ≤ ℓ * (v + b) := by
    rw [show v ^ 2 - b ^ 2 = (v - b) * (v + b) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hv.le hb.le)]
    exact mul_le_mul_of_nonneg_right hq (add_nonneg hv.le hb.le)
  have hdot : |vecDot x y| ≤ (u ^ 2 + ℓ * (v + b)) / 2 := by
    have e : |2 * vecDot x y| = 2 * |vecDot x y| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
    rw [hcos] at e
    have h := abs_add_le (u ^ 2) (v ^ 2 - b ^ 2)
    rw [abs_of_nonneg (sq_nonneg u)] at h
    rw [← add_sub_assoc] at h
    linarith only [e, h, hN]
  have hscale : vecDot (u⁻¹ • x) (v⁻¹ • y) = (u⁻¹ * v⁻¹) * vecDot x y := by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  change |vecDot (u⁻¹ • x) (v⁻¹ • y)| ≤ _
  rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hu.le) (inv_nonneg.mpr hv.le))]
  have h₁ : u / (2 * v) ≤ 2 * (a / b) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hv)).mpr
    have hx : u ≤ (5 / 4) * a := by linarith only [hpu', hℓa]
    have hy : (3 / 4) * b ≤ v := by linarith only [hpv, hℓa, hab]
    have hmul := mul_le_mul_of_nonneg_left hy (show 0 ≤ a / b by positivity)
    have hprod : a / b * ((3 / 4) * b) = (3 / 4) * a := by field_simp
    rw [hprod] at hmul
    linarith only [hx, hmul, ha]
  have h₂ : (v + b) / (2 * u * v) ≤ 4 / a := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * u * v) ha).mpr
    have huv : a ≤ 4 / 3 * u := by linarith only [hpu, hℓa]
    have hvb : b ≤ 4 / 3 * v := by linarith only [hpv, hℓa, hab]
    have hV := mul_le_mul_of_nonneg_left (show v + b ≤ 7 / 3 * v by linarith) ha.le
    have hU := mul_le_mul_of_nonneg_right huv (show 0 ≤ 7 / 3 * v by positivity)
    have hP : 0 ≤ u * v := mul_nonneg hu.le hv.le
    nlinarith only [hV, hU, hP]
  calc
    _ ≤ (u⁻¹ * v⁻¹) * ((u ^ 2 + ℓ * (v + b)) / 2) :=
      mul_le_mul_of_nonneg_left hdot (by positivity)
    _ = u / (2 * v) + ℓ * ((v + b) / (2 * u * v)) := by
      field_simp [hu.ne', hv.ne']
    _ ≤ 2 * (a / b) + 4 * (ℓ / a) := by
      refine add_le_add h₁ ((mul_le_mul_of_nonneg_left h₂ hℓ).trans_eq ?_)
      ring

end IsotropicDrift.Construction
