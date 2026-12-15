/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Analysis.NonlinearIteration

/-! # Level-set and absorption iterations

The level-set estimate applies to the upper and lower
truncations in Section 11 of an earlier version, the comparison on balls in
Section 11 of an earlier version, and the interval estimate in
Section 13 of an earlier version. The finite absorption iteration retains the
terminal cost used in Section 9 of an earlier version and its proof.
-/

public section

namespace IsotropicDrift.Foundations.SobolevAdapt

open Filter Finset
open scoped Topology

/-- Quantitative dyadic level-set iteration up to a terminal level.
The recurrence only needs to hold strictly below the terminal level. -/
theorem levelSet_dyadic_le {N : ℝ → ℝ} {t L M C a b q : ℝ}
    (hN : ∀ v, 0 ≤ N v) (hM : N t ≤ M)
    (hL : 0 < L) (hC : 0 ≤ C) (ha : 0 < a) (hab : a < b)
    (hq : 0 < q) (hdecay : q ^ (b - a) ≤ 1 / 2)
    (hstart : 2 * C * M ^ (b - a) ≤ L * q ^ a)
    (hrec : ∀ v w, t ≤ v → v < w → w < t + L →
      (w - v) * N w ^ a ≤ C * N v ^ b) (n : ℕ) :
    N (t + L * (1 - (1 / 2 : ℝ) ^ n)) ≤ M * q ^ n := by
  have hM0 : 0 ≤ M := (hN t).trans hM
  have hb : 0 < b := ha.trans hab
  let v (n : ℕ) := t + L * (1 - (1 / 2 : ℝ) ^ n)
  change N (v n) ≤ M * q ^ n
  induction n with
  | zero => simpa [v] using hM
  | succ n ih =>
    have hpow : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) _
    have hgap : v (n + 1) - v n = (L / 2) * (1 / 2 : ℝ) ^ n := by
      dsimp only [v]
      rw [pow_succ]
      ring
    have htv : t ≤ v n := by
      dsimp only [v]
      have hle : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [mul_nonneg hL.le (sub_nonneg.mpr hle)]
    have hlt : v n < v (n + 1) := sub_pos.mp (hgap ▸ mul_pos (half_pos hL) hpow)
    have htop : v (n + 1) < t + L := by
      dsimp only [v]
      linarith [mul_pos hL (pow_pos (by norm_num : 0 < (1 / 2 : ℝ)) (n + 1))]
    have hstep := hrec (v n) (v (n + 1)) htv hlt htop
    rw [hgap] at hstep
    have hsplit : M ^ b = M ^ a * M ^ (b - a) := by
      rw [← Real.rpow_add_of_nonneg hM0 ha.le (sub_nonneg.mpr hab.le)]
      congr 1
      ring
    have hqsplit : q ^ b = q ^ a * q ^ (b - a) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring
    have hdistrib (m : ℕ) (p : ℝ) :
        (M * q ^ m) ^ p = M ^ p * (q ^ p) ^ m := by
      rw [Real.mul_rpow hM0 (pow_nonneg hq.le _), ← Real.rpow_natCast_mul hq.le,
        mul_comm (m : ℝ), Real.rpow_mul_natCast hq.le]
    have hbound :
        C * (M * q ^ n) ^ b ≤ ((L / 2) * (1 / 2 : ℝ) ^ n) * (M * q ^ (n + 1)) ^ a := by
      rw [hdistrib, hdistrib, hsplit, hqsplit, mul_pow, pow_succ]
      calc
        C * (M ^ a * M ^ (b - a) * ((q ^ a) ^ n * (q ^ (b - a)) ^ n)) =
            C * M ^ (b - a) * (q ^ (b - a)) ^ n * (M ^ a * (q ^ a) ^ n) := by ring
        _ ≤ (L / 2 * q ^ a) * ((1 / 2 : ℝ) ^ n) * (M ^ a * (q ^ a) ^ n) := by
          have hstart' : C * M ^ (b - a) ≤ L / 2 * q ^ a := by linarith
          gcongr
        _ = L / 2 * (1 / 2 : ℝ) ^ n * (M ^ a * ((q ^ a) ^ n * q ^ a)) := by ring
    apply (Real.rpow_le_rpow_iff (hN _) (mul_nonneg hM0 (pow_nonneg hq.le _)) ha).mp
    apply le_of_mul_le_mul_left _ (mul_pos (half_pos hL) hpow)
    exact hstep.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hN _) ih hb.le) hC).trans hbound)

/-- Vanishing at the terminal level under the dyadic recurrence, without a
continuity assumption on the monotone distribution function. -/
theorem levelSet_eq_zero {N : ℝ → ℝ} {t L M C a b q : ℝ}
    (hN : ∀ v, 0 ≤ N v) (hmono : Antitone N) (hM : N t ≤ M)
    (hL : 0 < L) (hC : 0 ≤ C) (ha : 0 < a) (hab : a < b)
    (hq : 0 < q) (hq1 : q < 1) (hdecay : q ^ (b - a) ≤ 1 / 2)
    (hstart : 2 * C * M ^ (b - a) ≤ L * q ^ a)
    (hrec : ∀ v w, t ≤ v → v < w → w < t + L →
      (w - v) * N w ^ a ≤ C * N v ^ b) :
    N (t + L) = 0 := by
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul M) ?_) (hN _)
  intro n
  refine (hmono ?_).trans (levelSet_dyadic_le hN hM hL hC ha hab hq hdecay hstart hrec n)
  linarith [mul_nonneg hL.le (pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) n)]

/-- An explicit sufficient increment for Stampacchia vanishing. The free
positive increment also covers a zero source norm or an initially null set. -/
theorem levelSet_eq_zero_of_le_gap {N : ℝ → ℝ} {t L M C a b : ℝ}
    (hN : ∀ v, 0 ≤ N v) (hmono : Antitone N) (hM : N t ≤ M)
    (hL : 0 < L) (hC : 0 ≤ C) (ha : 0 < a) (hab : a < b)
    (hgap : 2 * C * M ^ (b - a) ≤ L * (1 / 2 : ℝ) ^ (a / (b - a)))
    (hrec : ∀ v w, t ≤ v → v < w → w < t + L →
      (w - v) * N w ^ a ≤ C * N v ^ b) :
    N (t + L) = 0 := by
  have hβ : 0 < b - a := sub_pos.mpr hab
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
  let q := (1 / 2 : ℝ) ^ (b - a)⁻¹
  have hq : 0 < q := Real.rpow_pos_of_pos hhalf _
  have hq1 : q < 1 := Real.rpow_lt_one hhalf.le hhalf1 (inv_pos.mpr hβ)
  refine levelSet_eq_zero hN hmono hM hL hC ha hab hq hq1 ?_ ?_ hrec
  · change ((1 / 2 : ℝ) ^ (b - a)⁻¹) ^ (b - a) ≤ _
    rw [Real.rpow_inv_rpow hhalf.le hβ.ne']
  · change _ ≤ L * ((1 / 2 : ℝ) ^ (b - a)⁻¹) ^ a
    rwa [← Real.rpow_mul hhalf.le, mul_comm (b - a)⁻¹ a, ← div_eq_mul_inv]

/-- The dimension-specific level-set bound used with the critical Dirichlet
Sobolev exponent and an `L^{2d}` source. A positive cutoff increment
`L ≥ 2 C M^(1/(2d)) / (1/2)^(d-2)` gives zero at the terminal level. -/
theorem levelSet_eq_zero_twoStar {d : ℕ} (hd : 3 ≤ d)
    {N : ℝ → ℝ} {t L M C : ℝ}
    (hN : ∀ v, 0 ≤ N v) (hmono : Antitone N) (hM : N t ≤ M)
    (hL : 0 < L) (hC : 0 ≤ C)
    (hgap : 2 * C * M ^ (1 / (2 * (d : ℝ))) ≤ L * (1 / 2 : ℝ) ^ ((d : ℝ) - 2))
    (hrec : ∀ v w, t ≤ v → v < w → w < t + L →
      (w - v) * N w ^ (((d : ℝ) - 2) / (2 * d)) ≤
        C * N v ^ (((d : ℝ) - 1) / (2 * d))) :
    N (t + L) = 0 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < (2 : ℝ) * d := by positivity
  have ha : 0 < ((d : ℝ) - 2) / (2 * d) := div_pos (by linarith) hden
  have hab : ((d : ℝ) - 2) / (2 * d) < ((d : ℝ) - 1) / (2 * d) :=
    div_lt_div_of_pos_right (by linarith) hden
  have hdiff : ((d : ℝ) - 1) / (2 * d) - ((d : ℝ) - 2) / (2 * d) = 1 / (2 * d) := by
    rw [← sub_div]
    ring
  have hquot : (((d : ℝ) - 2) / (2 * d)) / (1 / (2 * d)) = (d : ℝ) - 2 := by
    field_simp
  refine levelSet_eq_zero_of_le_gap hN hmono hM hL hC ha hab ?_ hrec
  rwa [hdiff, hquot]

/-- Finite Young-absorption iteration, retaining the value at the last
radius. Here `θ` is the absorbed factor and `B` is the growth of errors
between successive radii. -/
theorem youngAbsorption_le {F : ℕ → ℝ} {θ B A : ℝ}
    (hθ : 0 ≤ θ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hgeom : θ * B < 1)
    (hrec : ∀ n, F n ≤ θ * F (n + 1) + A * B ^ n) (n : ℕ) :
    F 0 ≤ θ ^ n * F n + A / (1 - θ * B) := by
  have hfinite (m : ℕ) :
      F 0 ≤ θ ^ m * F m + A * ∑ i ∈ range m, (θ * B) ^ i := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        F 0 ≤ θ ^ m * F m + A * ∑ i ∈ range m, (θ * B) ^ i := ih
        _ ≤ θ ^ m * (θ * F (m + 1) + A * B ^ m) +
            A * ∑ i ∈ range m, (θ * B) ^ i :=
          add_le_add_left (mul_le_mul_of_nonneg_left (hrec m) (pow_nonneg hθ _)) _
        _ = θ ^ (m + 1) * F (m + 1) + A * ∑ i ∈ range (m + 1), (θ * B) ^ i := by
          rw [sum_range_succ, pow_succ θ, mul_pow]
          ring
  have hsum : (∑ i ∈ range n, (θ * B) ^ i) ≤ 1 / (1 - θ * B) := by
    apply (le_div_iff₀ (sub_pos.mpr hgeom)).2
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg (mul_nonneg hθ hB) n]
  have hscaled := mul_le_mul_of_nonneg_left hsum hA
  rw [mul_one_div] at hscaled
  exact (hfinite n).trans (add_le_add_right hscaled _)

end IsotropicDrift.Foundations.SobolevAdapt
