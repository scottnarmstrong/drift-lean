/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DriftLimit.CubeTiling
public import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Ambient.Basis
import Mathlib.Tactic.Linarith

/-! # The grid of children and the separated partner

The paper, Section 10.
The integer unit grid is transported to the arbitrary real side length
and arbitrary center of the claim.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.ContractionClaim

open PoincareForms

/-- The centers of the side-R cubes in the (2q+1)-by-…-by-(2q+1) tiling
of the parent cube with center w. -/
@[expose] def childCenter {d : ℕ} (w : Vec d) (R : ℝ) (q : ℕ)
    (i : Fin d → Fin (2 * q + 1)) : Vec d :=
  w + R • latticePoint (DriftLimit.tileCenter 0 0 q i)

theorem childCenter_apply {d : ℕ} (w : Vec d) (R : ℝ) (q : ℕ)
    (i : Fin d → Fin (2 * q + 1)) (j : Fin d) :
    childCenter w R q i j = w j + R * ((i j : ℕ) - (q : ℝ)) := by
  simp [childCenter, latticePoint, DriftLimit.tileCenter]

/-- The standard children of an odd-sided grid tile the parent up to null
faces. The scale in the claim is odd since it is a power of three. -/
theorem child_grid_tiles {d : ℕ} (w : Vec d) {R : ℝ} (hR : 0 < R) (q : ℕ) :
    let ℓ := ((2 * q + 1 : ℕ) : ℝ) * R
    let Q := fun i => cube (childCenter w R q i) R
    (∀ i, Q i ⊆ cube w ℓ) ∧
      Pairwise (Function.onFun Disjoint Q) ∧ volume (cube w ℓ \ ⋃ i, Q i) = 0 := by
  intro ℓ Q
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hℓeq : ℓ = (2 * (q : ℝ) + 1) * R := by simp [ℓ]
  have hsub (i) : Q i ⊆ cube w ℓ := by
    intro x hx j hj
    obtain ⟨hl, hu⟩ := hx j hj
    rw [childCenter_apply] at hl hu
    have hj₀ : (0 : ℝ) ≤ (i j : ℕ) := Nat.cast_nonneg _
    have hj₁ : ((i j : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (i j).isLt
    change w j - ℓ / 2 < x j ∧ x j < w j + ℓ / 2
    rw [hℓeq]
    constructor
    · nlinarith only [hl, mul_nonneg hR.le hj₀]
    · nlinarith only [hu, mul_le_mul_of_nonneg_left hj₁ hR.le]
  have hdisj : Pairwise (Function.onFun Disjoint Q) := by
    intro i j hij
    obtain ⟨a, ha⟩ : ∃ a, i a ≠ j a := Function.ne_iff.mp hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hl, hu⟩ := hx a (mem_univ a)
    obtain ⟨hl', hu'⟩ := hy a (mem_univ a)
    rw [childCenter_apply] at hl hu hl' hu'
    rcases lt_or_gt_of_ne ha with hij' | hji'
    · have h : ((i a : ℕ) : ℝ) + 1 ≤ ((j a : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hij'
      nlinarith only [hu, hl', mul_le_mul_of_nonneg_left h hR.le]
    · have h : ((j a : ℕ) : ℝ) + 1 ≤ ((i a : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hji'
      nlinarith only [hu', hl, mul_le_mul_of_nonneg_left h hR.le]
  have hQm (i) : MeasurableSet (Q i) := (isOpen_cube _ _).measurableSet
  have hU : volume (⋃ i, Q i) = volume (cube w ℓ) := by
    rw [measure_iUnion hdisj hQm, tsum_fintype, volume_cube _ hℓ]
    simp only [Q, volume_cube _ hR, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp only [ℓ]
    rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
      ← Nat.cast_pow (α := ℝ), ENNReal.ofReal_natCast]
  refine ⟨hsub, hdisj, ?_⟩
  rw [measure_sdiff (iUnion_subset hsub) (MeasurableSet.iUnion hQm).nullMeasurableSet
    (hU.trans_ne (volume_cube_lt_top w hℓ).ne), hU, tsub_self]

/-- Translating a first child in the half ball by 65 child sides gives a
second child in the receiving ball. Their supremum distance is at least
64 R and their Euclidean pairwise distance is at most (65 + √d) R. -/
theorem exists_separated_child {d : ℕ} (w : Vec d) {R : ℝ} (hR : 0 < R)
    (q : ℕ) (a : Fin d) (hscale : (2080 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ))
    (i : Fin d → Fin (2 * q + 1)) :
    let ℓ := ((2 * q + 1 : ℕ) : ℝ) * R
    let z := childCenter w R q
    cube (z i) R ⊆ euclideanBall w (ℓ / 32) →
    ∃ j : Fin d → Fin (2 * q + 1), z j = z i + (65 * R) • basisVec a ∧
      cube (z j) R ⊆ euclideanBall w (ℓ / 16) ∧
      ∀ x ∈ cube (z i) R, ∀ y ∈ cube (z j) R,
        64 * R ≤ dist x y ∧ vecEuclideanNorm (x - y) ≤ (65 + Real.sqrt d) * R := by
  classical
  intro ℓ z hi
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hscale' : 2080 ≤ 2 * (q : ℝ) + 1 := by exact_mod_cast hscale
  have hℓeq : ℓ = (2 * (q : ℝ) + 1) * R := by simp [ℓ]
  have hc := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < ℓ / 32)).1
    (hi (center_mem_cube (z i) hR))
  have hca := (abs_apply_le_vecEuclideanNorm (z i - w) a).trans_lt hc
  have hia : ((i a : ℕ) : ℝ) - q < (2 * (q : ℝ) + 1) / 32 := by
    have hx := (abs_lt.1 hca).2
    change z i a - w a < ℓ / 32 at hx
    change childCenter w R q i a - w a < ℓ / 32 at hx
    rw [childCenter_apply, hℓeq] at hx
    apply (mul_lt_mul_iff_right₀ hR).mp
    linarith only [hx]
  have hjlt : (i a : ℕ) + 65 < 2 * q + 1 := by
    have h : ((i a : ℕ) : ℝ) + 65 < 2 * (q : ℝ) + 1 := by
      linarith only [hia, hscale']
    exact_mod_cast h
  let j := Function.update i a ⟨(i a : ℕ) + 65, hjlt⟩
  have hz : z j = z i + (65 * R) • basisVec a := by
    ext b
    change childCenter w R q j b = (childCenter w R q i + (65 * R) • basisVec a) b
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, childCenter_apply, childCenter_apply]
    by_cases hab : b = a
    · subst b
      simp only [j, Function.update_self, Fin.val_mk, Nat.cast_add, Nat.cast_ofNat,
        basisVec, Pi.single_eq_same, mul_one]
      ring
    · simp only [j, Function.update_of_ne hab, basisVec, Pi.single_eq_of_ne hab, mul_zero, add_zero]
  let v := (65 * R) • basisVec a
  have hv : vecEuclideanNorm v = 65 * R := by
    rw [vecEuclideanNorm_smul, vecEuclideanNorm_basisVec, abs_of_nonneg (by positivity), mul_one]
  have hsub {y : Vec d} (hy : y ∈ cube (z j) R) : y - v ∈ cube (z i) R := by
    intro b hb
    have hyb := hy b hb
    change z j b - R / 2 < y b ∧ y b < z j b + R / 2 at hyb
    rw [hz, Pi.add_apply] at hyb
    change z i b - R / 2 < y b - v b ∧ y b - v b < z i b + R / 2
    exact ⟨by linarith only [hyb.1], by linarith only [hyb.2]⟩
  have hjB : cube (z j) R ⊆ euclideanBall w (ℓ / 16) := by
    intro y hy
    have ho := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < ℓ / 32)).1
      (hi (hsub hy))
    have ht := vecEuclideanNorm_add_le (y - v - w) v
    rw [show y - v - w + v = y - w by abel, hv] at ht
    have hscaleR := mul_le_mul_of_nonneg_right hscale hR.le
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < ℓ / 16)).2
      (by change 2080 * R ≤ ℓ at hscaleR; linarith only [ho, ht, hscaleR])
  refine ⟨j, hz, hjB, fun x hx y hy => ⟨?_, ?_⟩⟩
  · have hx₁ := (hx a (mem_univ a)).2
    have hy₁ := (hy a (mem_univ a)).1
    change z j a - R / 2 < y a at hy₁
    change x a < z i a + R / 2 at hx₁
    rw [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec, Pi.single_eq_same, mul_one] at hy₁
    rw [dist_eq_norm]
    have hn := norm_le_pi_norm (x - y) a
    rw [Real.norm_eq_abs, Pi.sub_apply] at hn
    exact (show 64 * R ≤ |x a - y a| by linarith only [hx₁, hy₁, neg_abs_le (x a - y a)]).trans hn
  · have hD := hasEuclideanDiameterLE_cube (z i) hR hx (hsub hy)
    have ht := vecEuclideanNorm_add_le (x - (y - v)) (-v)
    rw [show x - (y - v) + -v = x - y by abel, vecEuclideanNorm_neg, hv] at ht
    rw [add_mul]
    linarith only [ht, hD]

end IsotropicDrift.Foundations.ContractionClaim

end
