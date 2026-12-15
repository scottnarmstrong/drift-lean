/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.FamilyParams

/-!
# The arithmetic of the family count

Pure real arithmetic: the parameter counts of `FamilyParams` are at most `A(d) T^{2d+1}` when
`S ≤ T`, `R ≤ (53 + 200 d) T`, `M ≤ 19 q²` and `q^{10 d} ≤ T`.
-/

public section

namespace IsotropicDrift.Construction

/-- The constant `c = 53 + 200 d + d + 7`. -/
noncomputable def famC (d : ℕ) : ℝ := 53 + 200 * d + d + 7

/-- The constant of the count of weight families. -/
noncomputable def famA (d : ℕ) : ℝ := famC d ^ (2 * d) * (115 ^ d + d * 19 ^ d)

theorem famC_pos (d : ℕ) : 0 < famC d := by unfold famC; positivity

theorem family_arith (d : ℕ) {T S R M q : ℝ} (hT : 1 ≤ T) (hS1 : 1 ≤ S) (hST : S ≤ T)
    (hR0 : 0 ≤ R) (hRT : R ≤ (53 + 200 * d) * T) (hq : 1 ≤ q) (hM0 : 0 < M)
    (hMq : M ≤ 19 * q ^ 2) (hqT : q ^ (10 * d) ≤ T) :
    (R + 1.2 * S + 1) ^ d * (R + 1.2 * S + 4.4 * S + 1) ^ d * (6 * M + 1) ^ d ≤
        famA d * T ^ (2 * d + 1) ∧
      (R + 2 * S + d + 1) ^ d * ((R + 2 * S) * M / S + 1) ^ d * d ≤ famA d * T ^ (2 * d + 1) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc := famC_pos d
  have hT0 : 0 < T := by linarith
  have hq0 : 0 < q := by linarith
  have hq2 : q ^ (2 * d) ≤ T := by
    by_cases hd : d = 0
    · subst hd; simpa using hT
    · exact (pow_le_pow_right₀ hq (by omega : 2 * d ≤ 10 * d)).trans hqT
  have hqq : (q ^ 2) ^ d ≤ T := by rw [← pow_mul]; exact hq2
  have hTd : 1 ≤ T ^ d := one_le_pow₀ hT
  have hdT : 0 ≤ (d : ℝ) * T := mul_nonneg hd0 hT0.le
  have hdT1 : (d : ℝ) * 1 ≤ d * T := mul_le_mul_of_nonneg_left hT hd0
  have hcd : (53 + 200 * (d : ℝ)) + 7 + d ≤ famC d := by unfold famC; linarith
  have a1 : R + 1.2 * S + 1 ≤ famC d * T := by
    have : (53 + 200 * (d : ℝ)) * T + 1.2 * T + T ≤ famC d * T := by
      unfold famC; linarith only [hdT, hT0]
    linarith
  have a2 : R + 1.2 * S + 4.4 * S + 1 ≤ famC d * T := by
    have : (53 + 200 * (d : ℝ)) * T + 5.6 * T + T ≤ famC d * T := by
      unfold famC; linarith only [hdT, hT0]
    linarith
  have a3 : 6 * M + 1 ≤ 115 * q ^ 2 := by
    have : 1 ≤ q ^ 2 := one_le_pow₀ hq
    linarith
  have a4 : R + 2 * S + d + 1 ≤ famC d * T := by
    have : (53 + 200 * (d : ℝ)) * T + 2 * T + d * T + T ≤ famC d * T := by
      unfold famC; linarith only [hdT, hT0]
    linarith only [this, hRT, hST, hdT1, hT]
  have a5 : (R + 2 * S) * M / S + 1 ≤ 19 * famC d * (q ^ 2 * T) := by
    have h1 : (R + 2 * S) * M / S = R * M / S + 2 * M := by field_simp
    have h2 : R * M / S ≤ R * M := div_le_self (by positivity) hS1
    have h3 : R * M ≤ (53 + 200 * (d : ℝ)) * T * (19 * q ^ 2) :=
      mul_le_mul hRT hMq hM0.le (by positivity)
    have hq1 : 1 ≤ q ^ 2 := one_le_pow₀ hq
    have hqT1 : q ^ 2 * 1 ≤ q ^ 2 * T := mul_le_mul_of_nonneg_left hT (sq_nonneg q)
    have h4 : 2 * M ≤ 38 * q ^ 2 * T := by linarith only [hMq, hqT1]
    have h5 : 1 ≤ q ^ 2 * T := by linarith only [hq1, hqT1]
    have : (53 + 200 * (d : ℝ)) * T * (19 * q ^ 2) + 38 * q ^ 2 * T + q ^ 2 * T ≤
        19 * famC d * (q ^ 2 * T) := by
      unfold famC
      linarith only [mul_nonneg (mul_nonneg hd0 hT0.le) (sq_nonneg q), h5]
    linarith
  have hAA : 115 ^ d ≤ (115 : ℝ) ^ d + d * 19 ^ d := by
    have : 0 ≤ (d : ℝ) * 19 ^ d := by positivity
    linarith
  have hAB : (d : ℝ) * 19 ^ d ≤ (115 : ℝ) ^ d + d * 19 ^ d := by
    have : 0 ≤ (115 : ℝ) ^ d := by positivity
    linarith
  constructor
  · calc (R + 1.2 * S + 1) ^ d * (R + 1.2 * S + 4.4 * S + 1) ^ d * (6 * M + 1) ^ d
        ≤ (famC d * T) ^ d * (famC d * T) ^ d * (115 * q ^ 2) ^ d := by
          have b1 : 0 ≤ R + 1.2 * S + 1 := by positivity
          have b2 : 0 ≤ R + 1.2 * S + 4.4 * S + 1 := by positivity
          have b3 : 0 ≤ 6 * M + 1 := by positivity
          gcongr
      _ = famC d ^ (2 * d) * 115 ^ d * (T ^ (2 * d) * (q ^ 2) ^ d) := by
          simp only [mul_pow]; rw [two_mul, pow_add, pow_add]; ring
      _ ≤ famC d ^ (2 * d) * 115 ^ d * (T ^ (2 * d) * T) := by gcongr
      _ = famC d ^ (2 * d) * 115 ^ d * T ^ (2 * d + 1) := by rw [pow_succ]
      _ ≤ famA d * T ^ (2 * d + 1) := by
          unfold famA
          have h0 : 0 ≤ famC d ^ (2 * d) * T ^ (2 * d + 1) := by positivity
          calc famC d ^ (2 * d) * 115 ^ d * T ^ (2 * d + 1)
              = (famC d ^ (2 * d) * T ^ (2 * d + 1)) * 115 ^ d := by ring
            _ ≤ (famC d ^ (2 * d) * T ^ (2 * d + 1)) * ((115 : ℝ) ^ d + d * 19 ^ d) :=
                mul_le_mul_of_nonneg_left hAA h0
            _ = _ := by ring
  · calc (R + 2 * S + d + 1) ^ d * ((R + 2 * S) * M / S + 1) ^ d * d
        ≤ (famC d * T) ^ d * (19 * famC d * (q ^ 2 * T)) ^ d * d := by
          have b1 : 0 ≤ R + 2 * S + d + 1 := by positivity
          have b2 : 0 ≤ (R + 2 * S) * M / S + 1 := by positivity
          gcongr
      _ = famC d ^ (2 * d) * (19 ^ d * d) * (T ^ (2 * d) * (q ^ 2) ^ d) := by
          simp only [mul_pow]; rw [two_mul, pow_add, pow_add]; ring
      _ ≤ famC d ^ (2 * d) * (19 ^ d * d) * (T ^ (2 * d) * T) := by gcongr
      _ = famC d ^ (2 * d) * (d * 19 ^ d) * T ^ (2 * d + 1) := by rw [pow_succ]; ring
      _ ≤ famA d * T ^ (2 * d + 1) := by
          unfold famA
          have h0 : 0 ≤ famC d ^ (2 * d) * T ^ (2 * d + 1) := by positivity
          calc famC d ^ (2 * d) * (d * 19 ^ d) * T ^ (2 * d + 1)
              = (famC d ^ (2 * d) * T ^ (2 * d + 1)) * (d * 19 ^ d) := by ring
            _ ≤ (famC d ^ (2 * d) * T ^ (2 * d + 1)) * ((115 : ℝ) ^ d + d * 19 ^ d) :=
                mul_le_mul_of_nonneg_left hAB h0
            _ = _ := by ring

end IsotropicDrift.Construction

end
