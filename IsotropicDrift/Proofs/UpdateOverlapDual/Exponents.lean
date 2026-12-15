/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateTrialCap.Scales

/-!
# The exponents of the overlap estimate

Section 11: "As `r^{-0.18τ} l^{3/2} ≤ r^{0.99δ₁}`". With `l = l_ν ∈ [L^{1/n_sub}/3,
3 L^{1/n_sub}]`, `L = 3^{m_{n+1} - m_n}`, `(1 + τ/2) m_n ≤ m_{n+1} ≤ (1 + τ/2) m_n + 1`,
`δ₁ = τ/(200 n_sub)`, `n_sub = 10 d` and `τ m_n ≥ 20 d (d+1)` this holds, and `l² ≥ d`
(used to round to the net).
-/

public section

open Real

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

theorem overlapDual_m_step_le (T : ScaleParameters K α) (n : ℕ) :
    (T.m (n + 1) : ℝ) ≤ (1 + K.tau α / 2) * (T.m n : ℝ) + 1 := by
  change (T.mShifted (n + 2 + 1) : ℝ) ≤ (1 + K.tau α / 2) * (T.mShifted (n + 2) : ℝ) + 1
  rw [ScaleParameters.mShifted]
  exact (Nat.ceil_lt_add_one (by
    have := hierarchy_tau_pos (K := K) T.one_lt_alpha
    positivity)).le

theorem overlapDual_m_step_ge (T : ScaleParameters K α) (n : ℕ) :
    (1 + K.tau α / 2) * (T.m n : ℝ) ≤ T.m (n + 1) := by
  change (1 + K.tau α / 2) * (T.mShifted (n + 2) : ℝ) ≤ (T.mShifted (n + 2 + 1) : ℝ)
  rw [ScaleParameters.mShifted]
  exact Nat.le_ceil _

theorem overlapDual_mBase_le (T : ScaleParameters K α) (n : ℕ) : T.mBase ≤ T.m n := by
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

theorem overlapDual_bigL_rpow (T : ScaleParameters K α) (n : ℕ) :
    T.bigL n ^ (1 / ((nSub d) : ℝ)) =
      (3 : ℝ) ^ (((T.m (n + 1) : ℝ) - (T.m n : ℝ)) / (nSub d)) := by
  have hm : T.m n ≤ T.m (n + 1) := by
    have h := overlapDual_m_step_ge T n
    have ht := hierarchy_tau_pos (K := K) T.one_lt_alpha
    have h1 : (T.m n : ℝ) ≤ (1 + K.tau α / 2) * (T.m n : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [ht])
    exact_mod_cast h1.trans h
  have hL : T.bigL n = (3 : ℝ) ^ (((T.m (n + 1) : ℝ) - (T.m n : ℝ))) := by
    rw [ScaleParameters.bigL, ScaleParameters.r, ScaleParameters.r,
      Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  rw [hL, ← Real.rpow_mul (by norm_num), mul_one_div]

/-- **The exponents of the overlap estimate** (Section 11), at large base scale. -/
theorem overlapDual_scale_facts (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      (d : ℝ) ≤ substepRatio p n ν ^ 2 ∧
        T.r n ^ (-0.18 * K.tau α) * substepRatio p n ν ^ (3 / 2 : ℝ) ≤
          T.r n ^ (0.99 * K.delta1 α) := by
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  have ht := hierarchy_tau_pos (K := K) hα
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨⌈20 * d * (d + 1) / K.tau α⌉₊, fun T hT E η Λ n ν => ?_⟩
  intro p
  have hM : 20 * (d : ℝ) * (d + 1) / K.tau α ≤ (T.m n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hT.trans (overlapDual_mBase_le T n))
  rw [div_le_iff₀ ht] at hM
  set M : ℝ := (T.m n : ℝ) with hMdef
  set τ : ℝ := K.tau α with hτ
  have hns : (nSub d : ℝ) = 10 * d := by unfold nSub; push_cast; ring
  have hns0 : (0 : ℝ) < nSub d := by rw [hns]; linarith
  have hns30 : (30 : ℝ) ≤ nSub d := by rw [hns]; linarith
  have hΔlo : τ / 2 * M ≤ (T.m (n + 1) : ℝ) - M := by
    have := overlapDual_m_step_ge T n; linarith only [this]
  have hΔhi : (T.m (n + 1) : ℝ) - M ≤ τ / 2 * M + 1 := by
    have := overlapDual_m_step_le T n; linarith only [this]
  set Δ : ℝ := (T.m (n + 1) : ℝ) - M with hΔ
  have hl := trialCap_substepRatio_bounds (by omega : 0 < d) p n ν
  rw [overlapDual_bigL_rpow] at hl
  have hr3 : ∀ a : ℝ, T.r n ^ a = (3 : ℝ) ^ (M * a) := fun a => by
    rw [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hlpos : 0 < substepRatio p n ν := lt_of_lt_of_le (by positivity) hl.1
  constructor
  · -- `d ≤ l²`
    have h1 : (3 : ℝ) ^ ((d : ℝ) + 1) ≤ (3 : ℝ) ^ (Δ / nSub d) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [le_div_iff₀ hns0, hns]
      nlinarith only [hΔlo, hM]
    have h2 : (3 : ℝ) ^ ((d : ℝ) + 1) = 3 ^ d * 3 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]
    have h3 : (d : ℝ) ≤ 3 ^ d := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    have h4 : (3 : ℝ) ^ d ≤ substepRatio p n ν := by
      have := hl.1
      rw [div_le_iff₀ (by norm_num)] at this
      linarith only [this, h1, h2]
    have h5 : 1 ≤ substepRatio p n ν := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)).trans h4
    nlinarith only [h3, h4, h5]
  · -- the exponents
    have hup : substepRatio p n ν ^ (3 / 2 : ℝ) ≤
        (3 * (3 : ℝ) ^ (Δ / nSub d)) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hlpos.le hl.2 (by norm_num)
    have hexp : (3 * (3 : ℝ) ^ (Δ / nSub d)) ^ (3 / 2 : ℝ) =
        (3 : ℝ) ^ (3 / 2 + 3 / 2 * (Δ / nSub d)) := by
      have h3 : 3 * (3 : ℝ) ^ (Δ / nSub d) = (3 : ℝ) ^ (1 + Δ / nSub d) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
      rw [h3, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [hr3, hr3]
    calc (3 : ℝ) ^ (M * (-0.18 * τ)) * substepRatio p n ν ^ (3 / 2 : ℝ)
        ≤ (3 : ℝ) ^ (M * (-0.18 * τ)) * (3 : ℝ) ^ (3 / 2 + 3 / 2 * (Δ / nSub d)) := by
          gcongr
          exact hup.trans_eq hexp
      _ = (3 : ℝ) ^ (M * (-0.18 * τ) + (3 / 2 + 3 / 2 * (Δ / nSub d))) :=
          (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (3 : ℝ) ^ (M * (0.99 * K.delta1 α)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hδ : K.delta1 α = τ / (200 * nSub d) := rfl
          rw [hδ]
          have hD : Δ / nSub d ≤ (τ / 2 * M + 1) / nSub d :=
            div_le_div_of_nonneg_right hΔhi hns0.le
          have hu : 20 ≤ τ * M := by nlinarith only [hM, hd3]
          rw [show M * (0.99 * (τ / (200 * nSub d))) = 0.99 * (τ * M) / (200 * nSub d) by
            field_simp]
          have key : M * (-0.18 * τ) + (3 / 2 + 3 / 2 * ((τ / 2 * M + 1) / nSub d)) ≤
              0.99 * (τ * M) / (200 * nSub d) := by
            rw [← sub_nonneg]
            have e : 0.99 * (τ * M) / (200 * nSub d) - (M * (-0.18 * τ) +
                (3 / 2 + 3 / 2 * ((τ / 2 * M + 1) / nSub d))) =
                (0.99 * (τ * M) / 200 + (0.18 * (τ * M) - 3 / 2) * nSub d -
                  3 / 4 * (τ * M) - 3 / 2) / nSub d := by
              field_simp
              ring
            rw [e]
            refine div_nonneg ?_ hns0.le
            nlinarith only [hu, hns30, mul_nonneg (sub_nonneg.mpr hns30)
              (show (0 : ℝ) ≤ 0.18 * (τ * M) - 3 / 2 by linarith only [hu])]
          linarith only [key, mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 3 / 2)]

end IsotropicDrift.UpdateOverlapDual

end
