/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Foundations.GeomGram.Basic

/-!
# Uniqueness of nearest points in a common sphere patch

The normalized midpoint of distinct tied minimizers gives a closer point
in the same sphere patch (Section 7 of an earlier version).
-/

@[expose] public section

namespace IsotropicDrift.Construction

open PDE Set

variable {d : ℕ}

private theorem dot_add (x y z : Vec d) : vecDot x (y + z) = vecDot x y + vecDot x z := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dot_smul (x y : Vec d) (r : ℝ) : vecDot x (r • y) = r * vecDot x y := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem normSq_sub_eq (x y : Vec d) :
    vecNormSq (x - y) = vecNormSq x + vecNormSq y - 2 * vecDot x y := by
  rw [sub_eq_add_neg, vecNormSq_add_expand, ← neg_one_smul ℝ y, dot_smul, vecNormSq_smul]
  ring

private theorem norm_sub_le {x y z : Vec d} :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  rw [← sub_add_sub_cancel x y z]
  exact vecEuclideanNorm_add_le _ _

/-- Distinct tied points within one sphere radius admit a closer point on the sphere. -/
theorem exists_closer_sphere_point_of_tie
    (c : Vec d) {R : ℝ} (hR : 0 < R) (V : Submodule ℝ (Vec d))
    {p q x : Vec d} (hp : vecNormSq (p - c) = R ^ 2) (hq : vecNormSq (q - c) = R ^ 2)
    (hpV : p - c ∈ V) (hqV : q - c ∈ V)
    (hneq : p ≠ q)
    (htie : vecEuclideanNorm (x - p) = vecEuclideanNorm (x - q))
    (hnear : vecEuclideanNorm (x - p) < R) :
    ∃ z : Vec d, vecNormSq (z - c) = R ^ 2 ∧ z - c ∈ V ∧
      vecEuclideanNorm (z - p) ≤ vecEuclideanNorm (p - q) ∧
      vecEuclideanNorm (x - z) < vecEuclideanNorm (x - p) := by
  let u := p - c
  let v := q - c
  let X := x - c
  let m := (1 / 2 : ℝ) • (u + v)
  have hu : vecNormSq u = R ^ 2 := hp
  have hv : vecNormSq v = R ^ 2 := hq
  have hdiff : u - v = p - q := by unfold u v; abel
  have hxs (y : Vec d) :
      vecEuclideanNorm (x - (c + y)) ^ 2 =
        vecNormSq X + vecNormSq y - 2 * vecDot X y := by
    have h : x - (c + y) = X - y := by unfold X; abel
    rw [h, vecEuclideanNorm_sq, normSq_sub_eq]
  have hpu : c + u = p := add_sub_cancel _ _
  have hqv : c + v = q := add_sub_cancel _ _
  have huSq := hxs u
  have hvSq := hxs v
  rw [hpu, hu] at huSq
  rw [hqv, hv] at hvSq
  have hdot : vecDot X u = vecDot X v := by rw [htie] at huSq; linarith only [huSq, hvSq]
  have hdotPos : 0 < vecDot X u := by
    have h := pow_lt_pow_left₀ hnear (vecEuclideanNorm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    linarith only [h, huSq, vecNormSq_nonneg X]
  have hmDot : vecDot X m = vecDot X u := by
    unfold m
    rw [dot_smul, dot_add, ← hdot]
    ring
  have hm : m ≠ 0 := by
    intro hm0
    rw [hm0, show vecDot X 0 = 0 by simp [vecDot]] at hmDot
    linarith only [hmDot, hdotPos]
  have hmNorm : 0 < vecEuclideanNorm m :=
    lt_of_le_of_ne (vecEuclideanNorm_nonneg _) (Ne.symm fun h =>
      hm (vecEuclideanNorm_eq_zero_iff.mp h))
  have hqdiff : 0 < vecNormSq (u - v) := by
    rw [hdiff]
    exact lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm fun h =>
      hneq (sub_eq_zero.mp (vecNormSq_eq_zero_iff.mp h)))
  have hmSq : vecNormSq m < R ^ 2 := by
    have hsub := normSq_sub_eq u v
    rw [hu, hv] at hsub
    unfold m
    rw [vecNormSq_smul, vecNormSq_add_expand, hu, hv]
    nlinarith only [hsub, hqdiff]
  have hmLt : vecEuclideanNorm m < R :=
    lt_of_pow_lt_pow_left₀ 2 hR.le (by rwa [vecEuclideanNorm_sq])
  let a := R / vecEuclideanNorm m
  have ha : 1 < a := (lt_div_iff₀ hmNorm).mpr (by simpa only [one_mul] using hmLt)
  let z := c + a • m
  have hzVec : z - c = a • m := add_sub_cancel_left _ _
  have hzNorm : vecEuclideanNorm (z - c) = R := by
    rw [hzVec, vecEuclideanNorm_smul, abs_of_pos (zero_lt_one.trans ha)]
    exact div_mul_cancel₀ _ hmNorm.ne'
  have hz : vecNormSq (z - c) = R ^ 2 := by
    rw [← vecEuclideanNorm_sq, hzNorm]
  have hzV : z - c ∈ V := by
    rw [hzVec]
    exact V.smul_mem a (V.smul_mem _ (V.add_mem hpV hqV))
  have hmu : m - u = (1 / 2 : ℝ) • (q - p) := by
    have h : q - p = v - u := by unfold v u; abel
    have hL : m = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := smul_add _ _ _
    have hR' : (1 / 2 : ℝ) • (q - p) = (1 / 2 : ℝ) • v - (1 / 2 : ℝ) • u := by
      rw [h]
      exact smul_sub _ _ _
    rw [hL, hR']
    have hh : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u = u := by
      rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
    calc
      _ = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v -
          ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u) := by rw [hh]
      _ = _ := by abel
  have hmU : vecEuclideanNorm (m - u) = vecEuclideanNorm (p - q) / 2 := by
    rw [hmu, vecEuclideanNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      vecEuclideanNorm_sub_comm q p]
    ring
  have huNorm : vecEuclideanNorm u = R := by
    change Real.sqrt (vecNormSq u) = R
    rw [hu, Real.sqrt_sq hR.le]
  have hRadial : vecEuclideanNorm ((a • m) - m) ≤ vecEuclideanNorm (m - u) := by
    have he : a • m - m = (a - 1) • m := by rw [sub_smul, one_smul]
    rw [he, vecEuclideanNorm_smul, abs_of_pos (sub_pos.mpr ha), sub_mul, one_mul,
      show a * vecEuclideanNorm m = R from div_mul_cancel₀ _ hmNorm.ne']
    have h := norm_sub_le (x := u) (y := m) (z := 0)
    rw [sub_zero, sub_zero, huNorm, vecEuclideanNorm_sub_comm u m] at h
    linarith only [h]
  have hzp : vecEuclideanNorm (z - p) ≤ vecEuclideanNorm (p - q) := by
    have he : z - p = a • m - u := by unfold z u; abel
    rw [he]
    have h := norm_sub_le (x := a • m) (y := m) (z := u)
    linarith only [h, hRadial, hmU]
  refine ⟨z, hz, hzV, hzp, ?_⟩
  have hzSq : vecEuclideanNorm (x - z) ^ 2 =
      vecNormSq X + R ^ 2 - 2 * (a * vecDot X u) := by
    change vecEuclideanNorm (x - (c + a • m)) ^ 2 = _
    rw [hxs, dot_smul, hmDot]
    have he : vecNormSq (a • m) = R ^ 2 := by
      rw [← hzVec, ← vecEuclideanNorm_sq, hzNorm]
    rw [he]
  have hmore := mul_lt_mul_of_pos_right ha hdotPos
  have hlt : vecEuclideanNorm (x - z) ^ 2 < vecEuclideanNorm (x - p) ^ 2 := by
    rw [one_mul] at hmore
    linarith only [hzSq, huSq, hmore]
  exact lt_of_pow_lt_pow_left₀ 2 (vecEuclideanNorm_nonneg _) hlt

end IsotropicDrift.Construction
