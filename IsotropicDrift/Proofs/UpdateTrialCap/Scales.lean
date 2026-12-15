/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The substep scales behind the cap threshold

The arithmetic of Section 11: with `l_ν = s_{ν+1}/s_ν ∈ [L^{1/n_sub}/3, 3 L^{1/n_sub}]`
(Section 11) and `d_ν ≤ d_0 = 2 ε_n L^{-5/4}` (Section 11), one has
`l_ν d_ν ≤ 6 L^{1/n_sub} ε_n L^{-5/4}`.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem trialCap_m_step (T : ScaleParameters K α) (n : ℕ) :
    (1 + K.tau α / 2) * (T.m n : ℝ) ≤ T.m (n + 1) := by
  change (1 + K.tau α / 2) * (T.mShifted (n + 2) : ℝ) ≤ (T.mShifted (n + 2 + 1) : ℝ)
  rw [ScaleParameters.mShifted]
  exact Nat.le_ceil _

private theorem trialCap_m_mono (T : ScaleParameters K α) (n : ℕ) : T.m n ≤ T.m (n + 1) := by
  have h := trialCap_m_step T n
  have ht := hierarchy_tau_pos (K := K) T.one_lt_alpha
  have h1 : (T.m n : ℝ) ≤ (1 + K.tau α / 2) * (T.m n : ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [ht])
  exact_mod_cast h1.trans h

private theorem trialCap_mBase_le_m (T : ScaleParameters K α) (n : ℕ) : T.mBase ≤ T.m n := by
  have ht := hierarchy_tau_pos (K := K) T.one_lt_alpha
  have h : ∀ i, T.mBase ≤ T.mShifted i := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have h1 : (T.mShifted i : ℝ) ≤ (1 + K.tau α / 2) * (T.mShifted i : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [ht])
      have h2 : T.mShifted i ≤ T.mShifted (i + 1) := by
        rw [ScaleParameters.mShifted]
        exact_mod_cast h1.trans (Nat.le_ceil _)
      exact ih.trans h2
  exact h (n + 2)

private theorem trialCap_r_pos (T : ScaleParameters K α) (n : ℕ) : 0 < T.r n := by
  unfold ScaleParameters.r
  positivity

private theorem trialCap_bigL_pos (T : ScaleParameters K α) (n : ℕ) : 0 < T.bigL n :=
  div_pos (trialCap_r_pos T _) (trialCap_r_pos T _)

private theorem trialCap_eps_pos (T : ScaleParameters K α) (n : ℕ) : 0 < T.eps n :=
  div_pos (Real.rpow_pos_of_pos (trialCap_r_pos T _) _) (by norm_num)

/-- `L^{1/n_sub} = 3^{(m_{n+1} - m_n)/n_sub}`. -/
private theorem trialCap_bigL_rpow (T : ScaleParameters K α) (n : ℕ) :
    T.bigL n ^ (1 / ((nSub d) : ℝ)) =
      (3 : ℝ) ^ (((T.m (n + 1) - T.m n : ℕ) : ℝ) / (nSub d)) := by
  have hm := trialCap_m_mono T n
  have hL : T.bigL n = (3 : ℝ) ^ ((T.m (n + 1) - T.m n : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, ScaleParameters.bigL, ScaleParameters.r, ScaleParameters.r,
      pow_sub₀ _ (by norm_num) hm, div_eq_mul_inv]
  rw [hL, ← Real.rpow_mul (by norm_num), mul_one_div]

private theorem trialCap_substepRatio_eq (p : ConstructionParams d) (n ν : ℕ) :
    substepRatio p n ν =
      (3 : ℝ) ^ ((ν + 1) * (p.S.m (n + 1) - p.S.m n) / nSub d) /
        (3 : ℝ) ^ (ν * (p.S.m (n + 1) - p.S.m n) / nSub d) := by
  unfold substepRatio substepScale
  rw [mul_div_mul_left _ _ (trialCap_r_pos p.S n).ne']

/-- `L^{1/n_sub}/3 ≤ l_ν ≤ 3 L^{1/n_sub}` (Section 11). -/
theorem trialCap_substepRatio_bounds (hd : 0 < d) (p : ConstructionParams d) (n ν : ℕ) :
    p.S.bigL n ^ (1 / ((nSub d) : ℝ)) / 3 ≤ substepRatio p n ν ∧
      substepRatio p n ν ≤ 3 * p.S.bigL n ^ (1 / ((nSub d) : ℝ)) := by
  have hN : 0 < nSub d := by unfold nSub; omega
  set Δ := p.S.m (n + 1) - p.S.m n with hΔ
  obtain ⟨q, hq⟩ : ∃ q, q = Δ / nSub d := ⟨_, rfl⟩
  have hlow : q ≤ (ν + 1) * Δ / nSub d - ν * Δ / nSub d ∧
      (ν + 1) * Δ / nSub d - ν * Δ / nSub d ≤ q + 1 := by
    have h : (ν + 1) * Δ / nSub d =
        ν * Δ / nSub d + Δ / nSub d +
          if nSub d ≤ ν * Δ % nSub d + Δ % nSub d then 1 else 0 := by
      rw [add_one_mul, Nat.add_div hN]
    split_ifs at h <;> omega
  have hmono : ν * Δ / nSub d ≤ (ν + 1) * Δ / nSub d :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have heq : substepRatio p n ν =
      (3 : ℝ) ^ ((ν + 1) * Δ / nSub d - ν * Δ / nSub d) := by
    rw [trialCap_substepRatio_eq, pow_sub₀ _ (by norm_num) hmono, div_eq_mul_inv]
  have hqle : (q : ℝ) ≤ (Δ : ℝ) / (nSub d) := by
    rw [hq]
    exact Nat.cast_div_le
  have hqge : (Δ : ℝ) / (nSub d) ≤ (q : ℝ) + 1 := by
    have h : Δ < (q + 1) * nSub d := by
      have h1 := Nat.div_add_mod Δ (nSub d)
      have h2 := Nat.mod_lt Δ hN
      rw [add_one_mul, mul_comm q, hq]
      omega
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    exact_mod_cast h.le
  rw [trialCap_bigL_rpow, ← hΔ, heq]
  constructor
  · rw [div_le_iff₀ (by norm_num), ← pow_succ]
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hlow.1 1))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hqge)
  · refine (pow_le_pow_right₀ (by norm_num) hlow.2).trans ?_
    rw [pow_succ, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hqle

theorem trialCap_substepD_pos (p : ConstructionParams d) (n ν : ℕ) : 0 < substepD p n ν := by
  induction ν with
  | zero =>
    exact mul_pos (mul_pos (by norm_num) (trialCap_eps_pos p.S n))
      (Real.rpow_pos_of_pos (trialCap_bigL_pos p.S n) _)
  | succ ν ih =>
    have hl : 0 < substepRatio p n ν := by
      rw [trialCap_substepRatio_eq]
      positivity
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (trialCap_r_pos p.S n) _)
      (Real.rpow_pos_of_pos hl _)) ih

/-- At a large base exponent `r^{8δ₁} ≤ l_ν`, so the sequence `d_ν` of Section 11 does
not exceed `d_0`. -/
theorem trialCap_substepD_le_zero (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      substepD p n ν ≤ substepD p n 0 := by
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  have ht := hierarchy_tau_pos (K := K) hα
  have hN : 0 < nSub d := by unfold nSub; omega
  have hNr : (0 : ℝ) < nSub d := by exact_mod_cast hN
  refine ⟨⌈3 * (nSub d : ℝ) / K.tau α⌉₊, fun T hT E η Λ n ν => ?_⟩
  intro p
  have hstep : ∀ μ, substepD p n (μ + 1) ≤ substepD p n μ := by
    intro μ
    have hr := trialCap_r_pos p.S n
    have hl : 0 < substepRatio p n μ := by
      rw [trialCap_substepRatio_eq]
      positivity
    have hbase : 3 * (nSub d : ℝ) ≤ K.tau α * (T.m n : ℝ) := by
      have h : 3 * (nSub d : ℝ) / K.tau α ≤ (T.m n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hT.trans (trialCap_mBase_le_m T n))
      rw [div_le_iff₀ ht] at h
      linarith only [h]
    have hΔ : K.tau α / 2 * (T.m n : ℝ) ≤ ((T.m (n + 1) - T.m n : ℕ) : ℝ) := by
      rw [Nat.cast_sub (trialCap_m_mono T n)]
      have h := trialCap_m_step T n
      linarith only [h]
    -- `r^{8δ₁} ≤ L^{1/n_sub}/3`
    have hpow : T.r n ^ (8 * K.delta1 α) * 3 ≤ T.bigL n ^ (1 / ((nSub d) : ℝ)) := by
      have hr3 : T.r n ^ (8 * K.delta1 α) = (3 : ℝ) ^ ((T.m n : ℝ) * (8 * K.delta1 α)) := by
        rw [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h3 : (3 : ℝ) ^ ((T.m n : ℝ) * (8 * K.delta1 α)) * 3 =
          (3 : ℝ) ^ ((T.m n : ℝ) * (8 * K.delta1 α) + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
      rw [hr3, h3, trialCap_bigL_rpow]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [le_div_iff₀ hNr]
      have hδ : (T.m n : ℝ) * (8 * K.delta1 α) * (nSub d) =
          K.tau α * (T.m n : ℝ) / 25 := by
        rw [DimensionalConstants.delta1]
        field_simp
        ring
      have htm : 0 ≤ K.tau α * (T.m n : ℝ) := mul_nonneg ht.le (Nat.cast_nonneg _)
      rw [add_mul, one_mul, hδ]
      have hNnn : (0 : ℝ) ≤ nSub d := hNr.le
      linarith only [hbase, hΔ, htm, hNnn]
    have hratio : T.r n ^ (8 * K.delta1 α) ≤ substepRatio p n μ := by
      refine le_trans ?_ (trialCap_substepRatio_bounds (by omega) p n μ).1
      rw [le_div_iff₀ (by norm_num)]
      exact hpow
    have hfac : T.r n ^ (4 * K.delta1 α) * substepRatio p n μ ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hr.le _) hratio
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have he : (T.r n ^ (8 * K.delta1 α)) ^ (1 / 2 : ℝ) = T.r n ^ (4 * K.delta1 α) := by
        rw [← Real.rpow_mul (show 0 ≤ T.r n from hr.le)]
        congr 1
        ring
      rw [he] at h
      rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hl _)]
      exact h
    exact mul_le_of_le_one_left (trialCap_substepD_pos p n μ).le hfac
  exact antitone_nat_of_succ_le hstep (Nat.zero_le ν)

/-- The cap-threshold arithmetic of Section 11:
`l_ν d_ν ≤ 6 L^{1/n_sub} ε_n L^{-5/4}`. -/
theorem trialCap_ratio_mul_substepD_le (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      substepRatio p n ν * substepD p n ν ≤
        6 * (T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))) := by
  apply ForHierarchyScales.mono (trialCap_substepD_le_zero hd)
  intro K α T h E η Λ n ν p
  have hl := (trialCap_substepRatio_bounds (by omega) p n ν).2
  have hd0 := h E η Λ n ν
  have hD := (trialCap_substepD_pos p n ν).le
  have hL : 0 ≤ 3 * p.S.bigL n ^ (1 / ((nSub d) : ℝ)) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (trialCap_bigL_pos p.S n).le _)
  refine (mul_le_mul hl hd0 hD hL).trans_eq ?_
  change _ = 6 * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ)))
  rw [substepD]
  ring

end IsotropicDrift.Construction

end
