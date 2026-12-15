/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
public import IsotropicDrift.Proofs.UpdateSubstepLocal.Induction
import IsotropicDrift.Proofs.UpdateCleanCell.Excess

/-!
# The window of the cell masses (Section 11)

Cubes, balls and enlargements in the sup distance, and the arithmetic of the range side
`D_ν` of the cell masses: the neighbourhoods of the data read by `Y_W` lie in `x_W + 0.4 D_ν □₀`
(`3s + 8.1 Σ s_{μ+1} + C₁ N_{n+8} r ≤ 12 s`).
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.UpdateConcentration

namespace IsotropicDrift.Proofs.UpdateMeasMass

variable {d : ℕ}

/-- The enlargement of a cube is a larger cube. -/
theorem thicken_cube_subset (x : Vec d) {s R : ℝ} (hR : 0 ≤ R) :
    thicken R (cube x s) ⊆ cube x (s + 2 * R) := by
  rintro z (hz | ⟨y, hy, hzy⟩)
  · exact UpdateCleanCell.cube_mono_side (by linarith only [hR]) hz
  · intro i _
    have h1 := hy i (mem_univ i)
    have h2 : |z i - y i| < R := by
      have := (dist_pi_lt_iff (lt_of_le_of_lt dist_nonneg hzy)).1 hzy i
      rwa [Real.dist_eq] at this
    rw [abs_lt] at h2
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- A Euclidean ball lies in the cube of side twice the radius. -/
theorem eBall_subset_cube (x : Vec d) (r : ℝ) : eBall x r ⊆ cube x (2 * r) := by
  intro z hz i _
  have hr : 0 < r := lt_of_le_of_lt (vecEuclideanNorm_nonneg _) (show vecEuclideanNorm (z - x) < r from hz)
  have h1 : ‖z - x‖ ≤ vecEuclideanNorm (z - x) := norm_le_vecEuclideanNorm _
  have h2 : |z i - x i| ≤ ‖z - x‖ := by
    have := norm_le_pi_norm (z - x) i
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  have h3 : |z i - x i| < r := lt_of_le_of_lt (h2.trans h1) (show vecEuclideanNorm (z - x) < r from hz)
  rw [abs_lt] at h3
  constructor <;> linarith only [h3.1, h3.2]

/-- A cube of side `2H` lies in the Euclidean ball of radius `√d H`, at most any larger `s`. -/
theorem cube_subset_eBall (x : Vec d) {H s : ℝ} (hd : 0 < d) (hH : 0 < H)
    (h : Real.sqrt d * H ≤ s) : cube x (2 * H) ⊆ eBall x s := by
  intro z hz
  have hlt : ‖z - x‖ < H := by
    refine (pi_norm_lt_iff hH).2 fun i => ?_
    have := hz i (mem_univ i)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith only [this.1, this.2]
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  change vecEuclideanNorm (z - x) < s
  calc vecEuclideanNorm (z - x) ≤ Real.sqrt d * ‖z - x‖ := vecEuclideanNorm_le_sqrt_natCast_mul_norm _
    _ < Real.sqrt d * H := mul_lt_mul_of_pos_left hlt hs
    _ ≤ s := h

/-- The sum of the next scales is at most `1.1` times the last one. -/
theorem sum_scale_le (s : ℕ → ℝ) (hpos : ∀ j, 0 < s j) (ν : ℕ)
    (hrat : ∀ j < ν, 1000 * s j ≤ s (j + 1)) :
    ∑ μ ∈ Finset.range ν, s (μ + 1) ≤ 1.1 * s ν := by
  induction ν with
  | zero =>
    rw [Finset.sum_range_zero]
    linarith only [hpos 0]
  | succ ν ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun j hj => hrat j (Nat.lt_succ_of_lt hj)
    have h2 := hrat ν (Nat.lt_succ_self ν)
    have h3 := hpos (ν + 1)
    linarith only [h1, h2, h3]

/-- The scales increase along the substeps. -/
theorem scale_mono_of_ratio (s : ℕ → ℝ) (hpos : ∀ j, 0 < s j) {a b : ℕ} (hab : a ≤ b)
    (hrat : ∀ j < b, 1000 * s j ≤ s (j + 1)) : s a ≤ s b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    have h1 := ih fun j hj => hrat j (Nat.lt_succ_of_lt hj)
    have h2 := hrat b (Nat.lt_succ_self b)
    have h3 := hpos b
    linarith only [h1, h2, h3]

/-- **The window arithmetic of the cell masses** (Section 11): the enlargements of the data read
by `Y_W` lie in `x_W + 0.4 D_ν □₀`. -/
theorem window_arith (p : ConstructionParams d) {n ν : ℕ} {C₁ : ℝ}
    (hC₁ : 1300 * Real.sqrt d + 30 ≤ C₁)
    (hN : (1 : ℝ) ≤ (p.S.capN (n + 8) : ℝ))
    (hH : p.rShifted (n + 1) ≤ substepScale p n ν)
    (hrat : ∀ j < ν, 1000 * substepScale p n j ≤ substepScale p n (j + 1))
    (hD0 : updateRange p C₁ n 0 ≤ substepScale p n 1) :
    8 * p.rShifted (n + 1) + 2 * (1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n) +
        60 * p.S.r n ≤ 0.4 * updateRange p C₁ n ν ∧
      6 * substepScale p n ν + 2 * (subLocReach p n ν +
        1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n + 30 * p.S.r n) ≤
        0.4 * updateRange p C₁ n ν := by
  have hr := radius_pos p n
  set N : ℝ := (p.S.capN (n + 8) : ℝ) with hNdef
  set r := p.S.r n with hrdef
  set M : ℝ := 1300 * Real.sqrt d * N * r with hM
  have hsq := Real.sqrt_nonneg (d : ℝ)
  have hM0 : 0 ≤ M := by positivity
  have hCNr : M + 30 * r ≤ C₁ * N * r := by
    have h1 : 30 * r ≤ 30 * N * r := by
      have := mul_nonneg (sub_nonneg.2 hN) hr.le
      linarith only [this]
    have h2 : (1300 * Real.sqrt d + 30) * N * r ≤ C₁ * N * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (zero_le_one.trans hN)) hr.le
    have h3 : (1300 * Real.sqrt d + 30) * N * r = M + 30 * N * r := by rw [hM]; ring
    linarith only [h1, h2, h3]
  have hD0le : 6 * C₁ * N * r ≤ updateRange p C₁ n 0 := by
    unfold updateRange
    simp only [↓reduceIte]
    have hc := Nat.le_ceil (3 * C₁ * N)
    have : 6 * C₁ * N ≤ 2 * (⌈3 * C₁ * N⌉₊ : ℝ) + 1 := by linarith only [hc]
    calc 6 * C₁ * N * r ≤ (2 * (⌈3 * C₁ * N⌉₊ : ℝ) + 1) * r :=
          mul_le_mul_of_nonneg_right this hr.le
      _ = _ := rfl
  rcases Nat.eq_zero_or_pos ν with hν | hν
  · subst hν
    rw [substepScale_zero, subLocReach_zero] at *
    have hH' : p.rShifted (n + 1) ≤ r := hH
    constructor <;> linarith only [hD0le, hCNr, hM0, hr, hH']
  · set s := substepScale p n ν with hs
    have hspos : ∀ j, 0 < substepScale p n j := fun j => substepScale_pos p n j
    have hD : updateRange p C₁ n ν = 65 * s := by
      unfold updateRange
      simp only [hν.ne', ↓reduceIte]
      rfl
    have hT := sum_scale_le (substepScale p n) hspos ν hrat
    have h1ν : substepScale p n 1 ≤ s := scale_mono_of_ratio (substepScale p n) hspos hν hrat
    have hreach : subLocReach p n ν = 8.1 * ∑ μ ∈ Finset.range ν, substepScale p n (μ + 1) := rfl
    rw [hD, hreach]
    constructor <;> nlinarith only [hD0le, hD0, h1ν, hCNr, hH, hT, hM0, hr, hreach]

end IsotropicDrift.Proofs.UpdateMeasMass

end
