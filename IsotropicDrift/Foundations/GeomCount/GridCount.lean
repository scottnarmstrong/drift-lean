/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi

/-! # Counting aligned mesh cubes meeting a Euclidean observation ball -/

public section

open PDE Set

namespace IsotropicDrift.Foundations

/-- The mesh cubes meeting a radius-R Euclidean ball have at most
(ceil(2R/a)+1)^d distinct indices, for mesh side a. In particular only
5^d cubes can meet the ball of radius 2s when s < a.
aligned grid count. -/
theorem exists_finset_grid_cubes_meeting_ball {d : ℕ} (z : Vec d)
    {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    ∃ S : Finset (Fin d → ℤ), S.card ≤ (⌈2 * R / a⌉₊ + 1) ^ d ∧
      ∀ j : Fin d → ℤ, (∃ x ∈ euclideanBall z R, ∀ i,
        (j i : ℝ) * a ≤ x i ∧ x i ≤ ((j i : ℝ) + 1) * a) → j ∈ S := by
  let l (i : Fin d) := ⌊(z i - R) / a⌋
  let b : ℕ := ⌈2 * R / a⌉₊
  let D (i : Fin d) := Finset.Icc (l i) (l i + (b : ℤ))
  have hD (i : Fin d) : (D i).card = b + 1 := by
    rw [show D i = Finset.Icc (l i) (l i + (b : ℤ)) from rfl, Int.card_Icc]
    have h : l i + (b : ℤ) + 1 - l i = (b + 1 : ℕ) := by push_cast; ring
    rw [h, Int.toNat_natCast]
  refine ⟨Fintype.piFinset D, ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    simp only [hD, Finset.prod_const, Finset.card_univ, Fintype.card_fin, b, le_refl]
  · rintro j ⟨x, hx, hj⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    have hxi := (abs_apply_le_vecEuclideanNorm (x - z) i).trans_lt
      ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx)
    change |x i - z i| < R at hxi
    have hlo : (z i - R) / a < x i / a := by
      apply div_lt_div_of_pos_right _ ha
      linarith only [(abs_lt.mp hxi).1]
    have hup : x i / a < (z i + R) / a := by
      apply div_lt_div_of_pos_right _ ha
      linarith only [(abs_lt.mp hxi).2]
    have hfloor_lo : (l i : ℝ) ≤ (z i - R) / a := Int.floor_le _
    have hjr : x i / a ≤ (j i : ℝ) + 1 := (div_le_iff₀ ha).mpr (hj i).2
    have hzlo : l i < j i + 1 := by exact_mod_cast (hfloor_lo.trans_lt (hlo.trans_le hjr))
    have hl : l i ≤ j i := Int.lt_add_one_iff.mp hzlo
    have hjup : (j i : ℝ) < (z i + R) / a := ((le_div_iff₀ ha).mpr (hj i).1).trans_lt hup
    have hfloor : (z i - R) / a - 1 < (l i : ℝ) := Int.sub_one_lt_floor _
    have hce : (2 * R / a : ℝ) ≤ b := Nat.le_ceil _
    have hreal : (j i : ℝ) < (l i : ℝ) + (b : ℝ) + 1 := by
      rw [add_div] at hjup
      rw [sub_div] at hfloor
      rw [show 2 * R / a = R / a + R / a by ring] at hce
      linarith only [hjup, hfloor, hce]
    have hz : j i < l i + (b : ℤ) + 1 := by exact_mod_cast hreal
    exact Finset.mem_Icc.mpr ⟨hl, Int.lt_add_one_iff.mp hz⟩

/-- At scales above the observation radius, the doubled ball meets at
most five mesh intervals in each coordinate. -/
theorem exists_finset_grid_cubes_meeting_double_ball {d : ℕ} (z : Vec d)
    {s a : ℝ} (hs : 0 < s) (hsa : s < a) :
    ∃ S : Finset (Fin d → ℤ), S.card ≤ 5 ^ d ∧
      ∀ j : Fin d → ℤ, (∃ x ∈ euclideanBall z (2 * s), ∀ i,
        (j i : ℝ) * a ≤ x i ∧ x i ≤ ((j i : ℝ) + 1) * a) → j ∈ S := by
  have ha := hs.trans hsa
  obtain ⟨S, hcard, hcover⟩ := exists_finset_grid_cubes_meeting_ball z
    (show 0 < 2 * s by positivity) ha
  have hread : 2 * (2 * s) / a ≤ (4 : ℝ) := (div_le_iff₀ ha).mpr (by linarith)
  have hce : ⌈2 * (2 * s) / a⌉₊ ≤ 4 := Nat.ceil_le.mpr (by exact_mod_cast hread)
  exact ⟨S, hcard.trans (Nat.pow_le_pow_left (by omega) d), hcover⟩

end IsotropicDrift.Foundations
