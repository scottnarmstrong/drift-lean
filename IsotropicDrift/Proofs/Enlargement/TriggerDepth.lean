/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Foundations.GeomGram.Radial

/-!
# Depth of a trigger after a move

These estimates apply the first-order norm bound to the inward move and to the exterior
witness used for an earlier trigger.
-/

public section

open Set PDE IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem norm_move_le {p a v : Vec d} {δ : ℝ}
    (hv : vecEuclideanNorm v < vecEuclideanNorm (p - a))
    (hδ : vecEuclideanNorm v ^ 2 /
      (2 * (vecEuclideanNorm (p - a) - vecEuclideanNorm v)) ≤ δ) :
    vecEuclideanNorm (p - v - a) ≤
      vecEuclideanNorm (p - a) - vecDot v (unitNormal a p) + δ := by
  have hv' : vecEuclideanNorm (-v) < vecEuclideanNorm (p - a) := by
    rw [vecEuclideanNorm_neg]
    exact hv
  have h := norm_add_sub_sub_vecDot_le hv'
  rw [← sub_eq_add_neg p, vecEuclideanNorm_neg, vecDot_eq_dotProduct, neg_dotProduct,
    ← vecDot_eq_dotProduct] at h
  change vecEuclideanNorm (p - v - a) - vecEuclideanNorm (p - a) -
      (-vecDot v (unitNormal a p)) ≤ _ at h
  linarith only [h, hδ]

theorem new_trigger_depth_after_move {p a v : Vec d} {R H : ℝ}
    (hnear : (eBall a H ∩ eBall p (2.5 * R)).Nonempty)
    (hout : 4 * R < vecDot v (unitNormal a p))
    (hv : vecEuclideanNorm v < vecEuclideanNorm (p - a))
    (hδ : vecEuclideanNorm v ^ 2 /
      (2 * (vecEuclideanNorm (p - a) - vecEuclideanNorm v)) ≤ 0.01 * R) :
    1.49 * R < H - vecEuclideanNorm (p - v - a) := by
  obtain ⟨z, hzH, hzR⟩ := hnear
  have ht := vecEuclideanNorm_add_le (p - z) (z - a)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm p z] at ht
  have h₁ : vecEuclideanNorm (z - a) < H := hzH
  have h₂ : vecEuclideanNorm (z - p) < 2.5 * R := hzR
  have hp := norm_move_le hv hδ
  linarith only [ht, h₁, h₂, hp, hout]

theorem old_trigger_depth_after_move {p a v w : Vec d} {R H : ℝ}
    (ha : p ≠ a) (hw : w ∈ eBall p R)
    (hv : vecEuclideanNorm v < vecEuclideanNorm (p - a))
    (hδ : vecEuclideanNorm v ^ 2 /
      (2 * (vecEuclideanNorm (p - a) - vecEuclideanNorm v)) ≤ 0.01 * R)
    (hext : w + v - (1.5 * R) • unitNormal a p ∉ eBall a H)
    (he : vecEuclideanNorm ((w - p) + v - (1.5 * R) • unitNormal a p) <
      vecEuclideanNorm (p - a))
    (heδ : let e := (w - p) + v - (1.5 * R) • unitNormal a p
      vecEuclideanNorm e ^ 2 / (2 * (vecEuclideanNorm (p - a) - vecEuclideanNorm e)) ≤
        0.01 * R) :
    2 * (H - vecEuclideanNorm (p - a)) + 0.48 * R ≤
      H - vecEuclideanNorm (p - v - a) := by
  let u := unitNormal a p
  let e := (w - p) + v - (1.5 * R) • u
  have hu : vecEuclideanNorm u = 1 := vecEuclideanNorm_radialDir ha
  have hself : vecDot u u = 1 := vecDot_self_of_unit hu
  have hupper := (norm_add_sub_sub_vecDot_le he).trans heδ
  change vecEuclideanNorm (p + e - a) - vecEuclideanNorm (p - a) - vecDot e u ≤
    0.01 * R at hupper
  have hpoint : p + e = w + v - (1.5 * R) • u := by dsimp [e]; abel
  rw [hpoint] at hupper
  have hpH : H ≤ vecEuclideanNorm (w + v - (1.5 * R) • u - a) :=
    le_of_not_gt hext
  have hdot := abs_vecDot_le_vecEuclideanNorm_mul (w - p) u
  rw [hu, mul_one] at hdot
  have hwu : vecDot (w - p) u < R :=
    ((le_abs_self _).trans hdot).trans_lt hw
  have hdotEq : vecDot e u = vecDot (w - p) u + vecDot v u - 1.5 * R := by
    dsimp [e]
    rw [vecDot_eq_dotProduct, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
      ← vecDot_eq_dotProduct, ← vecDot_eq_dotProduct, ← vecDot_eq_dotProduct, hself, mul_one]
  rw [hdotEq] at hupper
  have hn := norm_move_le hv hδ
  change vecEuclideanNorm (p - v - a) ≤ vecEuclideanNorm (p - a) - vecDot v u + 0.01 * R at hn
  linarith only [hpH, hupper, hwu, hn]

end IsotropicDrift.Construction

end
