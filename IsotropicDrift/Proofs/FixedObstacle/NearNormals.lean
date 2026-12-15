/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Foundations.GeomGram.Radial
import IsotropicDrift.Proofs.FixedObstacle.Sphere

/-! # Normals at nearby points on a parent and child

The estimate holds at pairs of nearby points of the full spheres (Section 7 of an earlier version).
-/

public section

namespace IsotropicDrift.Construction

open PDE IsotropicDrift.Foundations

variable {d : ℕ}

private theorem norm_sub_le {x y z : Vec d} :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  rw [← sub_add_sub_cancel x y z]
  exact vecEuclideanNorm_add_le _ _

private theorem dot_add (x y z : Vec d) : vecDot x (y + z) = vecDot x y + vecDot x z := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dot_smul (x y : Vec d) (a : ℝ) : vecDot x (a • y) = a * vecDot x y := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The law of cosines bounds the angle between nearby child and parent normals. -/
private theorem abs_sphereNormal_dot_le_of_parent_incidence (child parent : LBall d)
    (hchild : 0 < child.radius) (hparent : 0 < parent.radius)
    (hP : vecEuclideanNorm (child.center - parent.center) = parent.radius)
    {p q : Vec d} (hp : vecEuclideanNorm (p - child.center) = child.radius)
    (hq : vecEuclideanNorm (q - parent.center) = parent.radius)
    {ell : ℝ} (hclose : vecEuclideanNorm (p - q) ≤ ell) :
    |vecDot (radialDir child.center p) (radialDir parent.center q)| ≤
      child.radius / (2 * parent.radius) + ell / child.radius +
      ell ^ 2 / (2 * child.radius * parent.radius) + (child.radius + ell) / parent.radius := by
  let b := child.radius
  let B := parent.radius
  let y := p - child.center
  let A := child.center - parent.center
  let a := vecEuclideanNorm (p - parent.center)
  let u := radialDir child.center p
  let v := radialDir parent.center child.center
  let w := radialDir parent.center q
  have hb : 0 < b := hchild
  have hB : 0 < B := hparent
  have hℓ : 0 ≤ ell := (vecEuclideanNorm_nonneg _).trans hclose
  have hy : vecEuclideanNorm y = b := hp
  have hA : vecEuclideanNorm A = B := hP
  have hqB : vecEuclideanNorm (q - parent.center) = B := hq
  have hdist : |a - B| ≤ ell := by
    have h₁ := norm_sub_le (x := p) (y := q) (z := parent.center)
    have h₂ := norm_sub_le (x := q) (y := p) (z := parent.center)
    rw [hqB, vecEuclideanNorm_sub_comm q p] at h₂
    rw [hqB] at h₁
    change a ≤ _ at h₁
    change _ ≤ _ + a at h₂
    apply abs_sub_le_iff.mpr
    constructor <;> linarith only [h₁, h₂, hclose]
  have habs : |a ^ 2 - B ^ 2| ≤ ell * (2 * B + ell) := by
    have hapos : 0 ≤ a := vecEuclideanNorm_nonneg _
    have hsum : 0 ≤ a + B := add_nonneg hapos hB.le
    have h₁ : a + B ≤ 2 * B + ell := by
      have hh := (le_abs_self (a - B)).trans hdist
      linarith only [hh]
    rw [show a ^ 2 - B ^ 2 = (a - B) * (a + B) by ring, abs_mul, abs_of_nonneg hsum]
    exact mul_le_mul hdist h₁ hsum hℓ
  have heq : a ^ 2 = b ^ 2 + B ^ 2 + 2 * vecDot y A := by
    unfold a
    rw [vecEuclideanNorm_sq, ← sub_add_sub_cancel p child.center parent.center, vecNormSq_add_expand]
    change vecNormSq y + 2 * vecDot y A + vecNormSq A = _
    rw [← vecEuclideanNorm_sq, hy, ← vecEuclideanNorm_sq, hA]
    ring
  have huv : |vecDot u v| ≤ b / (2 * B) + ell / b + ell ^ 2 / (2 * b * B) := by
    have hv_eq : vecDot u v = (b⁻¹ * B⁻¹) * vecDot y A := by
      unfold u v
      rw [radialDir_eq_of_norm_eq hp, radialDir_eq_of_norm_eq hP]
      change vecDot (b⁻¹ • y) (B⁻¹ • A) = _
      rw [dot_smul, vecDot_comm (b⁻¹ • y) A, dot_smul, vecDot_comm A y]
      ring
    have hdot : |vecDot y A| ≤ (ell * (2 * B + ell) + b ^ 2) / 2 := by
      have haux : 2 * vecDot y A = (a ^ 2 - B ^ 2) - b ^ 2 := by linarith only [heq]
      have h := abs_sub (a ^ 2 - B ^ 2) (b ^ 2)
      rw [← haux, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (sq_nonneg b)] at h
      linarith only [h, habs]
    rw [hv_eq, abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hb.le) (inv_nonneg.mpr hB.le))]
    apply (mul_le_mul_of_nonneg_left hdot (mul_nonneg (inv_nonneg.mpr hb.le) (inv_nonneg.mpr hB.le))).trans
    apply le_of_eq
    field_simp
    ring
  have hqC : vecEuclideanNorm (q - child.center) ≤ b + ell := by
    have ht := norm_sub_le (x := q) (y := p) (z := child.center)
    rw [vecEuclideanNorm_sub_comm q p] at ht
    change _ ≤ _ + vecEuclideanNorm y at ht
    rw [hy] at ht
    linarith only [ht, hclose]
  have hwv : vecEuclideanNorm (w - v) ≤ (b + ell) / B := by
    have h : w - v = B⁻¹ • (q - child.center) := by
      unfold w v
      rw [radialDir_eq_of_norm_eq hq, radialDir_eq_of_norm_eq hP]
      change B⁻¹ • (q - parent.center) - B⁻¹ • (child.center - parent.center) = _
      rw [← smul_sub]
      congr 1
      abel
    rw [h, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hB), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hqC hB.le
  have h₁ := abs_vecDot_le_vecEuclideanNorm_mul u (w - v)
  rw [show vecEuclideanNorm u = 1 from norm_radialDir_of_norm_eq hchild hp, one_mul] at h₁
  have hsum : vecDot u w = vecDot u v + vecDot u (w - v) := by
    rw [← dot_add]
    congr 1
    abel
  rw [hsum]
  exact (abs_add_le _ _).trans (add_le_add huv (h₁.trans hwv))

/-- The near-incidence estimate is at most five times the generation radius ratio. -/
theorem abs_sphereNormal_dot_le_mul_gap (child parent : LBall d)
    (hchild : 0 < child.radius) (hparent : 0 < parent.radius)
    (hP : vecEuclideanNorm (child.center - parent.center) = parent.radius) {p q : Vec d}
    (hp : vecEuclideanNorm (p - child.center) = child.radius)
    (hq : vecEuclideanNorm (q - parent.center) = parent.radius)
    {E : ℝ} (hE : 0 ≤ E) (hE' : E ≤ 1 / 100)
    (hrat : child.radius ≤ E * parent.radius)
    (hclose : vecEuclideanNorm (p - q) ≤ 3 * E * child.radius) :
    |vecDot (radialDir child.center p) (radialDir parent.center q)| ≤ 5 * E := by
  let b := child.radius
  let B := parent.radius
  have hb : 0 < b := hchild
  have hB : 0 < B := hparent
  have h := abs_sphereNormal_dot_le_of_parent_incidence child parent hchild hparent hP hp hq hclose
  change _ ≤ b / (2 * B) + (3 * E * b) / b +
    (3 * E * b) ^ 2 / (2 * b * B) + (b + 3 * E * b) / B at h
  have hratio : b / B ≤ E := (div_le_iff₀ hB).mpr hrat
  have hrat' : 0 ≤ b / B := div_nonneg hb.le hB.le
  have heq : b / (2 * B) + (3 * E * b) / b +
      (3 * E * b) ^ 2 / (2 * b * B) + (b + 3 * E * b) / B =
        3 * E + (1 / 2 + 9 * E ^ 2 / 2 + (1 + 3 * E)) * (b / B) := by
    field_simp [hb.ne', hB.ne']
    ring
  have hE₂ : E ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hE hE' 2
  rw [heq] at h
  have hfac : 1 / 2 + 9 * E ^ 2 / 2 + (1 + 3 * E) ≤ 2 := by
    linarith only [hE₂, hE']
  have hmul := mul_le_mul_of_nonneg_right hfac hrat'
  linarith only [h, hmul, hratio, hE]

end IsotropicDrift.Construction
