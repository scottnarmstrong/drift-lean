/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.RecordsSeal.ScalesBasic
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Foundations.Params.Absorption

/-!
# `p.records`, scales: the windows of the stages `n - 8, …, n` (Section 13)

The radii satisfy `100 r_{n-5}^{-2.25τ} r_{n-4} ≤ r_{n-8}^{1-.25τ}` and, for the later generations,
`r_{k-1}^{-2.25τ} r_k ≤ r_k^{1.85τ} r_{k-8}`, for a large base exponent.
-/

public section

open Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- `r_j = 3^{m_j}`. -/
theorem recordsSeal_r_eq (S : ScaleParameters K α) (j : ℕ) : S.r j = (3 : ℝ) ^ (S.m j) := rfl

/-- Iterates of the exponent sequence: `(1+τ/2)^i m_j ≤ m_{j+i} < (1+τ/2)^i m_j + i (1+τ/2)^{i-1}`. -/
theorem recordsSeal_m_iterate (S : ScaleParameters K α) (j i : ℕ) (hi : 0 < i) :
    (1 + K.tau α / 2) ^ i * (S.m j : ℝ) ≤ S.m (j + i) ∧
      (S.m (j + i) : ℝ) < (1 + K.tau α / 2) ^ i * S.m j + i * (1 + K.tau α / 2) ^ (i - 1) := by
  have ht := K.tau_pos S.one_lt_alpha
  have h := Scales.exponent_iterate (m₀ := S.mBase) ht.le (j + 2) i hi
  rw [show j + 2 + i = j + i + 2 by omega] at h
  simpa only [ScaleParameters.m, mShifted_eq_exponent] using h

/-- **Window of the old labels** (Section 13): `100 r_{n-5}^{-2.25τ} r_{n-4} ≤ r_{n-8}^{1-.25τ}`. -/
theorem recordsSeal_window_old (S : ScaleParameters K α)
    (hM : 6 / K.tau α ^ 2 ≤ (S.mBase : ℝ)) {n : ℕ} (hn : 8 ≤ n) :
    100 * (S.r (n - 5) ^ (-(2.25 * K.tau α)) * S.r (n - 4)) ≤ S.r (n - 8) ^ (1 - 0.25 * K.tau α) := by
  have ht := K.tau_pos S.one_lt_alpha
  have htm := K.tau_bounds (α := α) |>.1
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 8 := ⟨n - 8, by omega⟩
  have e5 : j + 8 - 5 = j + 3 := by omega
  have e4 : j + 8 - 4 = j + 4 := by omega
  have e8 : j + 8 - 8 = j := by omega
  rw [e5, e4, e8]
  obtain ⟨h3l, -⟩ := recordsSeal_m_iterate S j 3 (by norm_num)
  obtain ⟨-, h4u⟩ := recordsSeal_m_iterate S j 4 (by norm_num)
  have hmj : (S.mBase : ℝ) ≤ S.m j := by
    have := Scales.base_add_le_exponent ht S.one_le_mBase (j + 2)
    rw [ScaleParameters.m, mShifted_eq_exponent]
    exact_mod_cast (Nat.le_add_right _ _).trans this
  have hx : 6 ≤ K.tau α ^ 2 * S.m j := by
    have := mul_le_mul_of_nonneg_left (hM.trans hmj) (sq_nonneg (K.tau α))
    rwa [mul_div_cancel₀ _ (pow_pos ht 2).ne'] at this
  have hq : (1 + K.tau α / 2) ^ 3 * (1 - 1.75 * K.tau α) ≤ 1 - 0.25 * K.tau α - 1.8 * K.tau α ^ 2 := by
    nlinarith only [pow_nonneg ht.le 3, pow_nonneg ht.le 4, pow_nonneg ht.le 2, htm, ht]
  have hq4 : (1 + K.tau α / 2) ^ 4 = (1 + K.tau α / 2) ^ 3 * (1 + K.tau α / 2) := by ring
  have hc : ((4 : ℕ) : ℝ) * (1 + K.tau α / 2) ^ (4 - 1) ≤ 4.1 := by
    have h1 : 1 + K.tau α / 2 ≤ 257 / 256 := by linarith only [htm]
    have h2 : (1 + K.tau α / 2) ^ (4 - 1) ≤ (257 / 256) ^ 3 :=
      pow_le_pow_left₀ (by linarith only [ht]) h1 3
    have : (257 / 256 : ℝ) ^ 3 ≤ 1.02 := by norm_num
    norm_num
    linarith only [h2, this]
  have hmain : (5 : ℝ) + (-(2.25 * K.tau α)) * (S.m (j + 3) : ℝ) + (S.m (j + 4) : ℝ) ≤
      (1 - 0.25 * K.tau α) * (S.m j : ℝ) := by
    have h4u' : (S.m (j + 4) : ℝ) < (1 + K.tau α / 2) ^ 4 * (S.m j : ℝ) + 4.1 := by
      linarith only [h4u, hc]
    have h3 : (1 + K.tau α / 2) ^ 3 * (S.m j : ℝ) ≤ S.m (j + 3) := h3l
    have hA : -(2.25 * K.tau α) * (S.m (j + 3) : ℝ) ≤
        -(2.25 * K.tau α) * ((1 + K.tau α / 2) ^ 3 * (S.m j : ℝ)) :=
      mul_le_mul_of_nonpos_left h3 (by linarith only [ht])
    have hB : (1 + K.tau α / 2) ^ 4 * (S.m j : ℝ) +
        (-(2.25 * K.tau α)) * ((1 + K.tau α / 2) ^ 3 * (S.m j : ℝ)) =
        ((1 + K.tau α / 2) ^ 3 * (1 - 1.75 * K.tau α)) * (S.m j : ℝ) := by
      rw [hq4]; ring
    have hC := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (S.m j))
    nlinarith only [h4u', hA, hB, hC, hx]
  simp only [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  calc 100 * (3 ^ ((S.m (j + 3) : ℝ) * -(2.25 * K.tau α) + (S.m (j + 4) : ℝ))) ≤
      (3 : ℝ) ^ (5 : ℝ) * (3 ^ ((S.m (j + 3) : ℝ) * -(2.25 * K.tau α) + (S.m (j + 4) : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [show (3 : ℝ) ^ (5 : ℝ) = 243 by norm_num [← Real.rpow_natCast]]
        norm_num
    _ = (3 : ℝ) ^ (5 + ((S.m (j + 3) : ℝ) * -(2.25 * K.tau α) + (S.m (j + 4) : ℝ))) := by
        rw [← Real.rpow_add (by norm_num)]
    _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith only [hmain]

/-- **Window of the new labels** (Section 13): `r_{k-1}^{-2.25τ} r_k ≤ r_k^{1.85τ} r_{k-8}` for `k ≥ 8`. -/
theorem recordsSeal_window_new (S : ScaleParameters K α)
    (hM : 200 / K.tau α ≤ (S.mBase : ℝ)) {k : ℕ} (hk : 8 ≤ k) :
    S.r (k - 1) ^ (-(2.25 * K.tau α)) * S.r k ≤ S.r k ^ (1.85 * K.tau α) * S.r (k - 8) := by
  have ht := K.tau_pos S.one_lt_alpha
  have htm := K.tau_bounds (α := α) |>.1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
  have e1 : j + 8 - 1 = j + 7 := by omega
  have e8 : j + 8 - 8 = j := by omega
  rw [e1, e8]
  obtain ⟨h7l, -⟩ := recordsSeal_m_iterate S j 7 (by norm_num)
  obtain ⟨h8l, h8u⟩ := recordsSeal_m_iterate S j 8 (by norm_num)
  have hmj : (S.mBase : ℝ) ≤ S.m j := by
    have := Scales.base_add_le_exponent ht S.one_le_mBase (j + 2)
    rw [ScaleParameters.m, mShifted_eq_exponent]
    exact_mod_cast (Nat.le_add_right _ _).trans this
  have hx : 200 ≤ K.tau α * S.m j := by
    have := mul_le_mul_of_nonneg_left (hM.trans hmj) ht.le
    rwa [mul_div_cancel₀ _ ht.ne'] at this
  have hq1 : 1 ≤ (1 + K.tau α / 2) ^ 7 := one_le_pow₀ (by linarith only [ht])
  have hq1' : 1 ≤ (1 + K.tau α / 2) ^ 8 := one_le_pow₀ (by linarith only [ht])
  have hq8 : (1 + K.tau α / 2) ^ 8 ≤ 1 + 4 * K.tau α + 7.2 * K.tau α ^ 2 := by
    have hx0 : 0 ≤ K.tau α / 2 := by linarith only [ht]
    have hx1 : K.tau α / 2 ≤ 1 / 256 := by linarith only [htm]
    nlinarith only [pow_nonneg hx0 2, pow_nonneg hx0 3, pow_nonneg hx0 4, pow_nonneg hx0 5,
      pow_nonneg hx0 6, pow_nonneg hx0 7, pow_nonneg hx0 8, hx1, hx0, ht, htm]
  have hc : ((8 : ℕ) : ℝ) * (1 + K.tau α / 2) ^ (8 - 1) ≤ 8.3 := by
    have h1 : 1 + K.tau α / 2 ≤ 257 / 256 := by linarith only [htm]
    have h2 : (1 + K.tau α / 2) ^ (8 - 1) ≤ (257 / 256) ^ 7 :=
      pow_le_pow_left₀ (by linarith only [ht]) h1 7
    have : (257 / 256 : ℝ) ^ 7 ≤ 1.03 := by norm_num
    norm_num
    linarith only [h2, this]
  have hmain : (-(2.25 * K.tau α)) * (S.m (j + 7) : ℝ) + (S.m (j + 8) : ℝ) ≤
      (1.85 * K.tau α) * (S.m (j + 8) : ℝ) + (S.m j : ℝ) := by
    have h8u' : (S.m (j + 8) : ℝ) < (1 + K.tau α / 2) ^ 8 * (S.m j : ℝ) + 8.3 := by
      linarith only [h8u, hc]
    have hm0 : (0 : ℝ) ≤ S.m j := Nat.cast_nonneg _
    have hA : (-(2.25 * K.tau α)) * (S.m (j + 7) : ℝ) ≤
        (-(2.25 * K.tau α)) * ((1 + K.tau α / 2) ^ 7 * (S.m j : ℝ)) :=
      mul_le_mul_of_nonpos_left h7l (by linarith only [ht])
    have hB : (1.85 * K.tau α) * ((1 + K.tau α / 2) ^ 8 * (S.m j : ℝ)) ≤
        (1.85 * K.tau α) * (S.m (j + 8) : ℝ) :=
      mul_le_mul_of_nonneg_left h8l (by linarith only [ht])
    have hC : (2.25 * K.tau α) * (S.m j : ℝ) ≤
        (2.25 * K.tau α) * ((1 + K.tau α / 2) ^ 7 * (S.m j : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith only [ht])
      nlinarith only [hq1, hm0]
    have hD : (1.85 * K.tau α) * (S.m j : ℝ) ≤
        (1.85 * K.tau α) * ((1 + K.tau α / 2) ^ 8 * (S.m j : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith only [ht])
      nlinarith only [hq1', hm0]
    have hE := mul_le_mul_of_nonneg_right hq8 hm0
    nlinarith only [h8u', hA, hB, hC, hD, hE, hx, htm, ht]
  simp only [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [hmain]

/-- The windows and the growth of the radii as statements under the parameter prefix. -/
theorem forParameters_windows : ForParameters fun p : ConstructionParams d =>
    (∀ n : ℕ, 8 ≤ n →
      100 * (p.S.r (n - 5) ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n - 4)) ≤
        p.S.r (n - 8) ^ (1 - 0.25 * p.K.tau p.α)) ∧
    (∀ k : ℕ, 8 ≤ k → p.S.r (k - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r k ≤
      p.S.r k ^ (1.85 * p.K.tau p.α) * p.S.r (k - 8)) ∧
    (∀ n : ℕ, 8 * p.S.r n ≤ p.S.r (n + 1)) ∧ (∀ n : ℕ, (4 : ℝ) ≤ p.S.r n ^ (0.12 * p.K.tau p.α)) := by
  apply forParameters_of_baseThreshold
  intro K E a ha had
  have ht := K.tau_pos ha
  obtain ⟨M₁, hM₁⟩ := ScaleParameters.eventually_const_le_r_rpow K ha 8
    (show 0 < K.tau a / 2 by positivity)
  obtain ⟨M₄, hM₄⟩ := ScaleParameters.eventually_const_le_r_rpow K ha 4
    (show 0 < 0.12 * K.tau a by positivity)
  refine ⟨max 40 (max M₁ (max M₄ (max ⌈6 / K.tau a ^ 2⌉₊ ⌈200 / K.tau a⌉₊))), fun S hS _ _ _ _ => ?_⟩
  have h40 : 40 ≤ S.mBase := (le_max_left _ _).trans hS
  have hM1 : M₁ ≤ S.mBase := (le_max_left _ _).trans ((le_max_right _ _).trans hS)
  have hM4 : M₄ ≤ S.mBase := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hS))
  have hM2 : ⌈6 / K.tau a ^ 2⌉₊ ≤ S.mBase := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hS)))
  have hM3 : ⌈200 / K.tau a⌉₊ ≤ S.mBase := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hS)))
  refine ⟨fun n hn => recordsSeal_window_old S ((Nat.le_ceil _).trans (by exact_mod_cast hM2)) hn,
    fun k hk => recordsSeal_window_new S ((Nat.le_ceil _).trans (by exact_mod_cast hM3)) hk,
    fun n => ?_, fun n => hM₄ S hM4 n⟩
  have h1 := recordsSeal_r_succ_ge S h40 n
  have hr := hierarchy_radius_pos S n
  have h8 := hM₁ S hM1 n
  calc 8 * S.r n ≤ S.r n ^ (K.tau a / 2) * S.r n := mul_le_mul_of_nonneg_right h8 hr.le
    _ = S.r n ^ (1 + K.tau a / 2) := by rw [add_comm, Real.rpow_add hr, Real.rpow_one]
    _ ≤ _ := h1

end IsotropicDrift.Construction.RecordsSeal

end
