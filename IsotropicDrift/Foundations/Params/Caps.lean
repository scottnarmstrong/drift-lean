/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Scales.Entrance

/-!
# Cap slopes in Appendix A

The input stage is (n=t-1), so the cap index (t+3) is (n+4).
-/

public section

namespace IsotropicDrift.ScaleParameters

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem shifted_eq (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [mShifted, Scales.exponent, ih]

/-- The first two inequalities of Appendix A. -/
theorem capN_lt (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (n : ℕ) :
    (S.m (n + 5) : ℝ) < 1.33 * S.m n ∧
    (S.capN (n + 4) : ℝ) < 1.33 * K.cSharp α * Real.logb 3 (S.r n) + 1 := by
  have ht := K.tau_pos S.one_lt_alpha
  have hm' : (S.m (n + 5) : ℝ) < 1.33 * S.m n := by
    simp only [m, shifted_eq]
    exact (Scales.entrance_a ht K.tau_bounds.1 hm).2.2 (n + 6) (n + 2) (by omega) (by omega)
  refine ⟨hm', ?_⟩
  have hr : 0 ≤ K.rSep := le_trans (by rw [cRad]; positivity) K.rSep_ge
  have hlog : 0 < Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
    Real.logb_pos (by norm_num) (by linarith only [K.two_le_cShell, hr])
  have hc : 0 < K.cSharp α := by unfold DimensionalConstants.cSharp; positivity
  have hlogr : Real.logb 3 (S.r n) = S.m n := by
    rw [r, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlogr, capN, show n + 4 + 1 = n + 5 by rfl]
  refine (Nat.ceil_lt_add_one (by positivity)).trans ?_
  have hp := mul_lt_mul_of_pos_left hm' hc
  linarith only [hp]

/-- The logarithmic bounds for the two cap bases in Appendix A. -/
theorem cSharp_log_bounds (hd : 3 ≤ d) (hα : 1 < α) :
    (3 : ℝ) ^ d * K.cSharp α * Real.logb 3 (4 * K.rSep + 4) ≤ K.tau α / 10 ^ 4 ∧
    K.cSharp α * Real.logb 3 (2 * K.cShell) ≤ K.tau α / 10 ^ 4 / 27 := by
  have ht := K.tau_pos hα
  have hr : 0 ≤ K.rSep := le_trans (by rw [cRad]; positivity) K.rSep_ge
  let D := 30 * (2 * K.cShell + 4 * K.rSep + 4)
  have hD : 0 < Real.logb 3 D :=
    Real.logb_pos (by norm_num) (by dsimp [D]; linarith only [K.two_le_cShell, hr])
  have ha : Real.logb 3 (4 * K.rSep + 4) ≤ Real.logb 3 D :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith only [hr])
      (by dsimp [D]; linarith only [K.two_le_cShell, hr])
  have hb : Real.logb 3 (2 * K.cShell) ≤ Real.logb 3 D :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith only [K.two_le_cShell])
      (by dsimp [D]; linarith only [K.two_le_cShell, hr])
  have hc : K.cSharp α * ((3 : ℝ) ^ d * Real.logb 3 D) = K.tau α / 10 ^ 4 := by
    change K.tau α / 10 ^ 4 / ((3 : ℝ) ^ d * Real.logb 3 D) *
      ((3 : ℝ) ^ d * Real.logb 3 D) = _
    exact div_mul_cancel₀ _ (by positivity)
  have hs : 0 ≤ K.cSharp α := by
    change 0 ≤ K.tau α / 10 ^ 4 / ((3 : ℝ) ^ d * Real.logb 3 D)
    positivity
  have h27 : (27 : ℝ) ≤ (3 : ℝ) ^ d := by
    calc
      _ = (3 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd
  constructor
  · calc
      _ = K.cSharp α * ((3 : ℝ) ^ d * Real.logb 3 (4 * K.rSep + 4)) := by ring
      _ ≤ K.cSharp α * ((3 : ℝ) ^ d * Real.logb 3 D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity)) hs
      _ = _ := hc
  · apply (le_div_iff₀ (by norm_num)).mpr
    calc
      _ = K.cSharp α * (27 * Real.logb 3 (2 * K.cShell)) := by ring
      _ ≤ K.cSharp α * (27 * Real.logb 3 D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num)) hs
      _ ≤ K.cSharp α * ((3 : ℝ) ^ d * Real.logb 3 D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h27 hD.le) hs
      _ = _ := hc

private theorem cap_power (S : ScaleParameters K α) (hm : 40 ≤ S.mBase)
    (n a : ℕ) {b p : ℝ} (hb : 1 ≤ b)
    (hp : (a : ℝ) * (1.33 * K.cSharp α) * Real.logb 3 b ≤ p) :
    b ^ (a * (20 + S.capN (n + 4))) ≤ b ^ (21 * a) * S.r n ^ p := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hl := Real.log_nonneg hb
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hn := (S.capN_lt hm n).2
  rw [r, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hn
  have hcap : (a : ℝ) * (20 + S.capN (n + 4)) ≤
      21 * a + (a : ℝ) * (1.33 * K.cSharp α) * S.m n := by
    have h := mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg (α := ℝ) a)
    linarith only [h]
  have h₁ := mul_le_mul_of_nonneg_right hcap hl
  rw [Real.logb, ← mul_div_assoc] at hp
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ h3).mp hp)
    (Nat.cast_nonneg (α := ℝ) (S.m n))
  apply (Real.log_le_log_iff (pow_pos hb0 _) (by unfold r; positivity)).mp
  rw [Real.log_pow, Real.log_mul (pow_pos hb0 _).ne' (Real.rpow_pos_of_pos (by unfold r; positivity) _).ne',
    Real.log_pow, Real.log_rpow (by unfold r; positivity), r, Real.log_pow]
  push_cast
  linarith only [h₁, h₂]

/-- The unabsorbed power bounds, with the slopes printed in Appendix A. -/
theorem cap_powers (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ {α : ℝ} (S : ScaleParameters K α), 40 ≤ S.mBase → ∀ n : ℕ,
      (4 * K.rSep + 4) ^ (6 * 3 ^ d * (20 + S.capN (n + 4))) ≤
        C * S.r n ^ (0.000798 * K.tau α) ∧
      (2 * K.cShell) ^ (5 * (20 + S.capN (n + 4))) ≤
        C * S.r n ^ (0.000025 * K.tau α) := by
  have hr : 0 ≤ K.rSep := le_trans (by rw [cRad]; positivity) K.rSep_ge
  refine ⟨max ((4 * K.rSep + 4) ^ (21 * (6 * 3 ^ d) : ℕ))
    ((2 * K.cShell) ^ (21 * 5 : ℕ)), ?_⟩
  intro α S hm n
  obtain ⟨ha, hb⟩ := cSharp_log_bounds (K := K) hd S.one_lt_alpha
  constructor
  · apply (S.cap_power hm n (6 * 3 ^ d) (by linarith only [hr]) ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by unfold r; positivity) _))
    push_cast
    linarith only [ha]
  · apply (S.cap_power hm n 5 (by linarith only [K.two_le_cShell]) ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by unfold r; positivity) _))
    push_cast
    linarith only [hb, (K.tau_pos S.one_lt_alpha).le]

private theorem cap_linear (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (n : ℕ) :
    ((6 * 3 ^ d * (20 + S.capN (n + 4)) : ℕ) : ℝ) ≤
      (6 * (3 : ℝ) ^ d * (21 + 1.33 * K.cSharp α)) * S.m n := by
  have hn := (S.capN_lt hm n).2
  rw [r, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hn
  have hm' : (1 : ℝ) ≤ S.m n := by
    rw [m, shifted_eq]
    exact_mod_cast S.one_le_mBase.trans ((Nat.le_add_right _ _).trans
      (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase (n + 2)))
  push_cast
  rw [mul_assoc (6 * (3 : ℝ) ^ d) (21 + 1.33 * K.cSharp α)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hn, hm']

/-- The logarithmic estimate used for (W_1), Appendix A and Section 13. -/
theorem capW1_log_bounds :
    ∃ C : ℝ, ∀ {α : ℝ} (S : ScaleParameters K α), 40 ≤ S.mBase → ∀ n : ℕ,
      let W₁ := ((6 * 3 ^ d * (20 + S.capN (n + 4)) : ℕ) : ℝ)
      W₁ ≤ C * Real.log (S.r n) ∧ W₁ ^ 2 ≤ C * Real.log (S.r n) ^ 2 := by
  let A := 6 * (3 : ℝ) ^ d * (21 + 1.33)
  let B := A / Real.log 3
  refine ⟨max B (B ^ 2), fun {α} S hm n => ?_⟩
  have hr : 0 ≤ K.rSep := le_trans (by rw [cRad]; positivity) K.rSep_ge
  have hlog : 0 ≤ Real.log (S.r n) := by
    rw [r, Real.log_pow]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hD : 1 ≤ Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) := by
    rw [← Real.logb_self_eq_one (show 1 < (3 : ℝ) by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by linarith only [K.two_le_cShell, hr])
  have hcs : K.cSharp α ≤ 1 := by
    unfold DimensionalConstants.cSharp
    have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hprod := mul_le_mul hpow hD (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hprod, K.tau_bounds (α := α) |>.1]
  have hA : 6 * (3 : ℝ) ^ d * (21 + 1.33 * K.cSharp α) ≤ A :=
    mul_le_mul_of_nonneg_left (by linarith only [hcs]) (by positivity)
  have hh : ((6 * 3 ^ d * (20 + S.capN (n + 4)) : ℕ) : ℝ) ≤ B * Real.log (S.r n) := by
    refine (S.cap_linear hm n).trans ((mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)).trans_eq ?_)
    rw [r, Real.log_pow]
    dsimp only [B]
    have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  exact ⟨hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog),
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

/-- The absorbed cap bounds in Appendix A, equation `e.rep.caps`. -/
theorem eventually_cap_powers (hd : 3 ≤ d) (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ (S : ScaleParameters K α), mbar ≤ S.mBase → ∀ n : ℕ,
      let W₀ := 5 * (20 + S.capN (n + 4))
      let W₁ := 6 * 3 ^ d * (20 + S.capN (n + 4))
      (W₁ : ℝ) ^ 2 * (4 * K.rSep + 4) ^ W₁ ≤ S.r n ^ (0.001 * K.tau α) ∧
      (2 * K.cShell) ^ W₀ ≤ S.r n ^ (0.0005 * K.tau α) := by
  have ht := K.tau_pos hα
  obtain ⟨C, HC⟩ := cap_powers (K := K) hd
  let B := 6 * (3 : ℝ) ^ d * (21 + 1.33 * K.cSharp α)
  obtain ⟨M₁, H₁⟩ := eventually_const_le_r_rpow K hα (max 1 C * B ^ 2)
    (show 0 < 0.000101 * K.tau α by positivity)
  obtain ⟨M₂, H₂⟩ := eventually_m_rpow_le_r_rpow K hα 2
    (show 0 < 0.000101 * K.tau α by positivity)
  obtain ⟨M₃, H₃⟩ := eventually_const_le_r_rpow K hα C
    (show 0 < 0.000475 * K.tau α by positivity)
  refine ⟨max 40 (max M₁ (max M₂ M₃)), fun S hm n => ?_⟩
  have hm₄₀ : 40 ≤ S.mBase := (le_max_left _ _).trans hm
  have hm₁ : M₁ ≤ S.mBase := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm₂ : M₂ ≤ S.mBase := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hm₃ : M₃ ≤ S.mBase := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hr : 0 < S.r n := by unfold r; positivity
  have hsep : 0 ≤ K.rSep := le_trans (by rw [cRad]; positivity) K.rSep_ge
  dsimp only
  constructor
  · have hw := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (S.cap_linear hm₄₀ n) 2
    have hp := (HC S hm₄₀ n).1
    have hp' := hp.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C)
      (Real.rpow_nonneg hr.le _))
    calc
      _ ≤ (B * S.m n) ^ 2 * (max 1 C * S.r n ^ (0.000798 * K.tau α)) :=
        mul_le_mul hw hp' (pow_nonneg (by linarith only [hsep]) _) (sq_nonneg _)
      _ = (max 1 C * B ^ 2) * (S.m n : ℝ) ^ (2 : ℝ) *
          S.r n ^ (0.000798 * K.tau α) := by
        rw [Real.rpow_two, mul_pow]
        ring
      _ ≤ (S.r n ^ (0.000101 * K.tau α) * S.r n ^ (0.000101 * K.tau α)) *
          S.r n ^ (0.000798 * K.tau α) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (H₁ S hm₁ n) (H₂ S hm₂ n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hr.le _)
      _ = _ := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  · calc
      _ ≤ C * S.r n ^ (0.000025 * K.tau α) := (HC S hm₄₀ n).2
      _ ≤ S.r n ^ (0.000475 * K.tau α) * S.r n ^ (0.000025 * K.tau α) :=
        mul_le_mul_of_nonneg_right (H₃ S hm₃ n) (Real.rpow_nonneg hr.le _)
      _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring

end IsotropicDrift.ScaleParameters

end
