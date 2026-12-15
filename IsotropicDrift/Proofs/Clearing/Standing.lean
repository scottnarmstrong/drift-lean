/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Explicit scale bounds for the fixed-obstacle analysis -/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem mShifted_succ_le_twice (S : ScaleParameters K α) (i : ℕ) :
    S.mShifted (i + 1) ≤ 2 * S.mShifted i := by
  rw [ScaleParameters.mShifted, Nat.ceil_le]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [hierarchy_tau_le (K := K) (α := α)]

private theorem mZero_le_four_base (S : ScaleParameters K α) :
    (S.m 0 : ℝ) ≤ 4 * (S.mBase : ℝ) := by
  have h₀ := mShifted_succ_le_twice S 0
  have h₁ := mShifted_succ_le_twice S 1
  change S.mShifted 1 ≤ 2 * S.mBase at h₀
  change S.mShifted 2 ≤ 2 * S.mShifted 1 at h₁
  have hm : S.m 0 ≤ 4 * S.mBase := by
    change S.mShifted 2 ≤ 4 * S.mBase
    omega
  exact_mod_cast hm

/-- A small dimensional upper bound on the radius ratio forces a lower bound
on the product of the scale exponent and the base exponent. -/
theorem tau_mul_base_ge_of_gHole_le (S : ScaleParameters K α) (B : ℝ)
    (hg : gHole S ≤ 2 * cRad d * cAttach d * (3 : ℝ) ^ (-B)) :
    B ≤ K.tau α * (S.mBase : ℝ) := by
  have hC : 0 < 2 * cRad d * cAttach d :=
    mul_pos (mul_pos (by norm_num) (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d))
  have hγ : gammaStar S ≤ (3 : ℝ) ^ (-B) := le_of_mul_le_mul_left hg hC
  unfold gammaStar ScaleParameters.r at hγ
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at hγ
  have hExp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mp hγ
  have hτ := hierarchy_tau_pos (K := K) S.one_lt_alpha
  have hMul := mul_le_mul_of_nonneg_left (mZero_le_four_base S) (show 0 ≤ K.tau α / 4 by positivity)
  linarith only [hExp, hMul]

/-- The dimensional requirements of the pointwise fixed-obstacle geometry
follow from sufficiently strong dimensional thresholds in Section 8. -/
theorem fixed_geometry_bounds_of_standing {κ : KitConstants d} {p : ConstructionParams d}
    (h : κ.Standing p) (hR : 49 ≤ κ.RStar)
    (hg : κ.gStar ≤ 2 * cRad d * cAttach d * (3 : ℝ) ^ (-100 : ℝ))
    (hg' : κ.gStar ≤ (1000000 * ((d : ℝ) + 1))⁻¹) :
    100 * (cRad d * cAttach d) ≤ p.K.rSep ∧
      100 ≤ p.K.tau p.α * p.S.mBase ∧
      0 < gHole p.S ∧ 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1 := by
  obtain ⟨_, _, hsep, hs, _, _⟩ := h
  have hA : 0 < 2 * cRad d * cAttach d :=
    mul_pos (mul_pos (by norm_num) (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d))
  have hS := (le_div_iff₀ hA).mp (show 50 ≤ p.K.rSep / (2 * cRad d * cAttach d) by
    linarith only [hR, hsep])
  have hD : 0 < 1000000 * ((d : ℝ) + 1) := by positivity
  refine ⟨?_, tau_mul_base_ge_of_gHole_le p.S 100 (hs.trans hg),
    mul_pos hA (gammaStar_pos p.S), ?_⟩
  · calc
      100 * (cRad d * cAttach d) = 50 * (2 * cRad d * cAttach d) := by ring
      _ ≤ p.K.rSep := hS
  · exact (mul_le_mul_of_nonneg_left (hs.trans hg') hD.le).trans_eq (mul_inv_cancel₀ hD.ne')

end IsotropicDrift.Construction
