/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFill
public import IsotropicDrift.Construction.Quotient
import IsotropicDrift.Proofs.Hierarchy.Volume
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exterior anchoring for a cut component

A supporting plane at a point of the closed update ball outside the
window exposes a small ball of the sampling annulus. Its volume provides
a scale-uniform lower bound for the anchoring set in Section 8.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem vecDot_add_left (u v w : Vec d) : vecDot (u + v) w = vecDot u w + vecDot v w := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem vecDot_smul_left (c : ℝ) (v w : Vec d) : vecDot (c • v) w = c * vecDot v w := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem vecDot_smul_right (c : ℝ) (v w : Vec d) : vecDot v (c • w) = c * vecDot v w := by
  rw [vecDot_comm, vecDot_smul_left, vecDot_comm w v]

private theorem norm_sub_le_via (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  rw [show x - z = (x - y) + (y - z) by abel]
  exact vecEuclideanNorm_add_le _ _

private theorem supporting_unit_normal {U : Set (Vec d)} (hU : IsOpen U) (hC : Convex ℝ U)
    (hne : U.Nonempty) {y₀ : Vec d} (hy₀ : y₀ ∉ U) :
    ∃ ν : Vec d, vecEuclideanNorm ν = 1 ∧
      ∀ y ∈ closure U, vecDot (y - y₀) ν ≤ 0 := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC hU hy₀
  let v : Vec d := fun i => f (basisVec i)
  have hfv (x : Vec d) : f x = vecDot x v := by
    conv_lhs => rw [← sum_smul_basisVec x]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, vecDot, v]
  have hv : v ≠ 0 := by
    intro hv
    obtain ⟨x, hx⟩ := hne
    have h := hf x hx
    rw [hfv, hfv, hv] at h
    simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, lt_self_iff_false] at h
  let c := (vecEuclideanNorm v)⁻¹
  have hvPos := lt_of_le_of_ne (vecEuclideanNorm_nonneg v)
    (Ne.symm fun h => hv (vecEuclideanNorm_eq_zero_iff.mp h))
  have hc := inv_pos.mpr hvPos
  have hfcl (y : Vec d) (hy : y ∈ closure U) : f y ≤ f y₀ := by
    have hclosed : IsClosed {x : Vec d | f x ≤ f y₀} :=
      isClosed_le f.continuous continuous_const
    exact closure_minimal (fun x hx => (hf x hx).le) hclosed hy
  refine ⟨c • v, ?_, ?_⟩
  · rw [vecEuclideanNorm_smul, abs_of_pos hc, inv_mul_cancel₀ hvPos.ne']
  · intro y hy
    rw [vecDot_smul_right, ← hfv, map_sub]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr (hfcl y hy))

private theorem eBall_subset_exterior_annulus {z y₀ ν : Vec d} {a : ℝ} (ha : 0 < a)
    (hν : vecEuclideanNorm ν = 1) (hy : y₀ ∈ closedEBall z (3.50 * a))
    {U : Set (Vec d)} (hU : ∀ y ∈ closure U, vecDot (y - y₀) ν ≤ 0) :
    eBall (z + (3.54 * a) • ν) (0.01 * a) ⊆ eAnnulus z (3.30 * a) (3.58 * a) \ closure U := by
  let c := z + (3.54 * a) • ν
  have hc : vecEuclideanNorm (c - z) = 3.54 * a := by
    rw [show c - z = (3.54 * a) • ν by dsimp only [c]; abel,
      vecEuclideanNorm_smul, abs_of_nonneg (by positivity), hν, mul_one]
  intro x hx
  have hx' : vecEuclideanNorm (x - c) < 0.01 * a := hx
  have hhigh := norm_sub_le_via x c z
  rw [hc] at hhigh
  have hlow := norm_sub_le_via c x z
  rw [hc, vecEuclideanNorm_sub_comm c x] at hlow
  refine ⟨⟨by linarith only [hx', hlow, ha], by linarith only [hx', hhigh, ha]⟩, ?_⟩
  intro hmem
  have hs := hU x hmem
  have ho : vecDot (z - y₀) ν ≥ -(3.50 * a) := by
    have ht := abs_vecDot_le_vecEuclideanNorm_mul (z - y₀) ν
    rw [hν, mul_one, vecEuclideanNorm_sub_comm z y₀] at ht
    have hy' : vecEuclideanNorm (y₀ - z) ≤ 3.50 * a := hy
    exact (abs_le.mp (ht.trans hy')).1
  have he : vecDot (x - c) ν > -(0.01 * a) := by
    have ht := abs_vecDot_le_vecEuclideanNorm_mul (x - c) ν
    rw [hν, mul_one] at ht
    exact (abs_lt.mp (ht.trans_lt hx')).1
  have hvv : vecDot ν ν = 1 := by
    rw [← vecNormSq, ← vecEuclideanNorm_sq, hν, one_pow]
  have hd : vecDot (x - y₀) ν =
      vecDot (x - c) ν + (3.54 * a) + vecDot (z - y₀) ν := by
    rw [show x - y₀ = (x - c) + (3.54 * a) • ν + (z - y₀) by dsimp only [c]; abel,
      vecDot_add_left, vecDot_add_left, vecDot_smul_left, hvv, mul_one]
  linarith only [hs, ho, he, hd, ha]

/-- The part of a cut ball's sampling annulus outside the closed window
contains a ball of radius (0.01 a). -/
theorem exists_fillExterior_ball {U : Set (Vec d)} (hU : IsOpen U) (hC : Convex ℝ U)
    (hne : U.Nonempty) {z : Vec d} {a : ℝ} (ha : 0 < a)
    (hcut : ¬ closedEBall z (3.50 * a) ⊆ U) :
    ∃ y : Vec d, eBall y (0.01 * a) ⊆ eAnnulus z (3.30 * a) (3.58 * a) \ closure U := by
  obtain ⟨y₀, hy₀, hyU⟩ := not_subset.mp hcut
  obtain ⟨ν, hν, hwall⟩ := supporting_unit_normal hU hC hne hyU
  exact ⟨z + (3.54 * a) • ν, eBall_subset_exterior_annulus ha hν hy₀ hwall⟩

/-- The measure lower bound for the anchor in the cut step, with the
constant fixed before the window, label center, and radius. -/
theorem fillExterior_volume_lower_bound :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ {U : Set (Vec d)}, IsOpen U → Convex ℝ U → U.Nonempty →
      ∀ {z : Vec d} {a : ℝ}, 0 < a → (¬ closedEBall z (3.50 * a) ⊆ U) →
      c * ENNReal.ofReal (a ^ d) ≤ volume (eAnnulus z (3.30 * a) (3.58 * a) \ closure U) := by
  refine ⟨volume (eBall (0 : Vec d) 0.01), pos_iff_ne_zero.mpr (volume_eBall_pos _ (by norm_num : (0 : ℝ) < 0.01)), ?_⟩
  intro U hU hC hne z a ha hcut
  obtain ⟨y, hy⟩ := exists_fillExterior_ball hU hC hne ha hcut
  refine le_trans ?_ (measure_mono hy)
  rw [volume_eBall_scale (0 : Vec d) y (by norm_num : (0 : ℝ) < 0.01)
    (by positivity : 0 < 0.01 * a),
    show (0.01 * a) / (0.01 : ℝ) = a by ring, mul_comm]

end IsotropicDrift.Construction

end
