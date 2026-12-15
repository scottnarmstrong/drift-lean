/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
import IsotropicDrift.Proofs.ContractionStep2.Absorb
import IsotropicDrift.Proofs.Density.Scales
import IsotropicDrift.Proofs.Excess.StageGeometry
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.BaseRows

/-! # The scale inequalities of `p.contraction.step`, Steps 3 and 4 (Section 10)

Every inequality below holds at every stage once the base exponent is large. -/

public section

open Real

namespace IsotropicDrift.Construction.ContrMean

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- `m_{n+1} ≥ m_n`, `m_{n+1} ≤ (1 + τ/2) m_n + 1` and the exponent of `H = r_n 3^h`. -/
private theorem exponent_facts (S : ScaleParameters K α) (n : ℕ) :
    S.m n ≤ S.m (n + 1) ∧
      ((S.m (n + 1) - S.m n : ℕ) : ℝ) ≤ K.tau α / 2 * S.m n + 1 ∧
      S.bigL n = (3 : ℝ) ^ (S.m (n + 1) - S.m n) := by
  have ht := K.tau_pos S.one_lt_alpha
  have hc : S.m (n + 1) = ⌈(1 + K.tau α / 2) * (S.m n : ℝ)⌉₊ := rfl
  have hm : S.m n ≤ S.m (n + 1) := by
    rw [hc]
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (S.m n))
      (by linarith only [ht] : 1 ≤ 1 + K.tau α / 2)).trans (Nat.le_ceil _)
  refine ⟨hm, ?_, ?_⟩
  · have h : (S.m (n + 1) : ℝ) < (1 + K.tau α / 2) * (S.m n : ℝ) + 1 := by
      rw [hc]
      exact Nat.ceil_lt_add_one (by positivity)
    rw [Nat.cast_sub hm]
    linarith only [h]
  · change (3 : ℝ) ^ S.m (n + 1) / (3 : ℝ) ^ S.m n = _
    rw [pow_sub₀ (3 : ℝ) (by norm_num) hm, div_eq_mul_inv]

private theorem radius_rpow (S : ScaleParameters K α) (n : ℕ) (s : ℝ) :
    S.r n ^ s = (3 : ℝ) ^ ((S.m n : ℝ) * s) := by
  unfold ScaleParameters.r
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- `L_n ≤ 3 r_n^{τ/2}`. -/
theorem contr_bigL_le (S : ScaleParameters K α) (n : ℕ) :
    S.bigL n ≤ 3 * S.r n ^ (K.tau α / 2) := by
  obtain ⟨-, h, hL⟩ := exponent_facts S n
  rw [hL, radius_rpow, ← Real.rpow_natCast]
  have h3 : (3 : ℝ) * (3 : ℝ) ^ ((S.m n : ℝ) * (K.tau α / 2)) =
      (3 : ℝ) ^ ((S.m n : ℝ) * (K.tau α / 2) + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  rw [h3]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  linarith only [h]

/-- `r_{n+1} = L_n r_n`. -/
private theorem radius_succ (S : ScaleParameters K α) (n : ℕ) :
    S.r (n + 1) = S.bigL n * S.r n := by
  have hr : S.r n ≠ 0 := by unfold ScaleParameters.r; positivity
  unfold ScaleParameters.bigL
  rw [div_mul_cancel₀ _ hr]

/-- `ε_{n+1} = L_n^{-τ} ε_n`. -/
theorem contr_eps_succ (S : ScaleParameters K α) (n : ℕ) :
    S.eps (n + 1) = S.bigL n ^ (-K.tau α) * S.eps n := by
  have hr : 0 ≤ S.r n := by unfold ScaleParameters.r; positivity
  have hL : 0 ≤ S.bigL n := by
    unfold ScaleParameters.bigL ScaleParameters.r
    positivity
  unfold ScaleParameters.eps
  rw [radius_succ, Real.mul_rpow hL hr, mul_div_assoc]

/-- `ε_{n+1} ≥ r_n^{-1.1τ} / (3 · 10⁴)`. -/
private theorem eps_succ_lower (S : ScaleParameters K α) (n : ℕ) :
    S.r n ^ (-(1.1 * K.tau α)) / (3 * 10 ^ 4) ≤ S.eps (n + 1) := by
  have ht := K.tau_pos S.one_lt_alpha
  have hτ : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
  have hr1 : 1 ≤ S.r n := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have hL : 0 < S.bigL n := by
    unfold ScaleParameters.bigL ScaleParameters.r
    positivity
  have hLup := contr_bigL_le S n
  have h1 : (3 * S.r n ^ (K.tau α / 2)) ^ (-K.tau α) ≤ S.bigL n ^ (-K.tau α) :=
    Real.rpow_le_rpow_of_nonpos hL hLup (neg_nonpos.mpr ht.le)
  have h2 : (1 / 3 : ℝ) * S.r n ^ (-(0.1 * K.tau α)) ≤
      (3 * S.r n ^ (K.tau α / 2)) ^ (-K.tau α) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    refine mul_le_mul ?_ ?_ (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (by norm_num) _)
    · rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hτ])
    · refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
      have h := mul_le_mul_of_nonneg_left
        (show K.tau α ≤ 0.2 by linarith only [hτ]) ht.le
      linarith only [h]
  have h3 : S.r n ^ (-(1.1 * K.tau α)) =
      S.r n ^ (-(0.1 * K.tau α)) * S.r n ^ (-K.tau α) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have h4 := mul_le_mul_of_nonneg_right (h2.trans h1) (Real.rpow_nonneg hr.le (-K.tau α))
  rw [contr_eps_succ]
  unfold ScaleParameters.eps
  rw [h3, mul_div_assoc']
  have h5 : S.r n ^ (-(0.1 * K.tau α)) * S.r n ^ (-K.tau α) / (3 * 10 ^ 4) =
      (1 / 3 * S.r n ^ (-(0.1 * K.tau α)) * S.r n ^ (-K.tau α)) / 10 ^ 4 := by ring
  rw [h5]
  exact div_le_div_of_nonneg_right h4 (by norm_num)

/-- `3^{-γ h} ≤ 3 L^{-3τ}` when `γ ≥ 4τ` (Section 10). -/
theorem contr_rate_le (S : ScaleParameters K α) (n : ℕ) {γ : ℝ} (hγ : 4 * K.tau α ≤ γ) :
    (3 : ℝ) ^ (-(γ * ((3 * (S.m (n + 1) - S.m n) / 4 : ℕ) : ℝ))) ≤
      3 * S.bigL n ^ (-(3 * K.tau α)) := by
  have ht := K.tau_pos S.one_lt_alpha
  have hτ : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  obtain ⟨-, -, hL⟩ := exponent_facts S n
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = S.m (n + 1) - S.m n := ⟨_, rfl⟩
  rw [hL, ← hΔ]
  have hh : (3 * (Δ : ℝ) - 3) ≤ 4 * ((3 * Δ / 4 : ℕ) : ℝ) := by
    have h : 3 * Δ ≤ 4 * (3 * Δ / 4) + 3 := by omega
    have h' : (3 : ℝ) * Δ ≤ 4 * ((3 * Δ / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h
    linarith only [h']
  have e : 3 * ((3 : ℝ) ^ Δ) ^ (-(3 * K.tau α)) =
      (3 : ℝ) ^ (1 + (Δ : ℝ) * (-(3 * K.tau α))) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
  rw [e]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h1 := mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) (3 * Δ / 4))
  have h2 := mul_le_mul_of_nonneg_left hh ht.le
  linarith only [h1, h2, hτ]

/-- `L_n^{1/4} ≤ r_{n+1}/H` (Section 10). -/
theorem contr_quarter_le_ratio (S : ScaleParameters K α) (n : ℕ) :
    S.bigL n ^ (1 / 4 : ℝ) ≤
      S.r (n + 1) / (S.r n * 3 ^ (3 * (S.m (n + 1) - S.m n) / 4)) := by
  obtain ⟨hm, -, hL⟩ := exponent_facts S n
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = S.m (n + 1) - S.m n := ⟨_, rfl⟩
  have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
  have hk : 3 * Δ / 4 ≤ Δ := by omega
  have e : S.r (n + 1) / (S.r n * 3 ^ (3 * Δ / 4)) = (3 : ℝ) ^ (Δ - 3 * Δ / 4) := by
    rw [radius_succ, hL, ← hΔ, pow_sub₀ (3 : ℝ) (by norm_num) hk]
    field_simp
  rw [← hΔ, e, hL, ← hΔ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (3 : ℝ) (Δ - _)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h : Δ ≤ 4 * (Δ - 3 * Δ / 4) := by omega
  have h' : (Δ : ℝ) ≤ 4 * ((Δ - 3 * Δ / 4 : ℕ) : ℝ) := by exact_mod_cast h
  linarith only [h']

/-- The errors of the iteration of Step 3 are at most `ε_{n+1}/128` each (Section 10). -/
theorem eventually_step3 (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) (ν : ℝ) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ,
      156 * S.eps n * S.bigL n ^ (-(3 * K.tau α)) ≤ S.eps (n + 1) / 128 ∧
      (4 / ν + 2) * S.r n ^ (-(1.6 * K.tau α)) ≤ S.eps (n + 1) / 128 := by
  have ht := K.tau_pos hα
  obtain ⟨M₁, H₁⟩ := ScaleParameters.eventually_const_le_bigL_rpow K hα (156 * 128)
    (s := 2 * K.tau α) (by positivity)
  obtain ⟨M₂, H₂⟩ := ScaleParameters.eventually_const_le_r_rpow K hα
    ((4 / ν + 2) * (128 * (3 * 10 ^ 4))) (s := 0.5 * K.tau α) (by positivity)
  refine ⟨max M₁ M₂, fun S hS n => ⟨?_, ?_⟩⟩
  · have h := H₁ S ((le_max_left _ _).trans hS) n
    have hL : 0 < S.bigL n := by
      unfold ScaleParameters.bigL ScaleParameters.r
      positivity
    have hε : 0 ≤ S.eps n := by unfold ScaleParameters.eps ScaleParameters.r; positivity
    have e : S.bigL n ^ (-(3 * K.tau α)) =
        S.bigL n ^ (-K.tau α) * (S.bigL n ^ (2 * K.tau α))⁻¹ := by
      rw [← Real.rpow_neg hL.le, ← Real.rpow_add hL]
      congr 1
      ring
    have hinv : (S.bigL n ^ (2 * K.tau α))⁻¹ ≤ (156 * 128 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h
    have hprod : 0 ≤ S.eps n * S.bigL n ^ (-K.tau α) :=
      mul_nonneg hε (Real.rpow_nonneg hL.le _)
    have h' := mul_le_mul_of_nonneg_left hinv hprod
    rw [contr_eps_succ, e]
    linarith only [h']
  · have h := H₂ S ((le_max_right _ _).trans hS) n
    have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
    have e : S.r n ^ (-(1.1 * K.tau α)) =
        S.r n ^ (0.5 * K.tau α) * S.r n ^ (-(1.6 * K.tau α)) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    have h' := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.le (-(1.6 * K.tau α)))
    rw [← e] at h'
    have hlow := eps_succ_lower S n
    linarith only [h', hlow]

/-- The count of the bad tiles and the gluing error are at most `ε_n` (Section 10). -/
theorem eventually_realization (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ,
      B * ((261 ^ d * S.capN (n + 8) : ℕ) : ℝ) *
          (S.r n / (S.r n * 3 ^ (3 * (S.m (n + 1) - S.m n) / 4))) ^ d +
        S.r n ^ (-(1.6 * K.tau α)) ≤ S.eps n := by
  have ht := K.tau_pos hα
  let cap := 512 * K.cSharp α + 1
  let C := 2 * 10 ^ 4 * (B * (261 : ℝ) ^ d * max cap 0 * (3 : ℝ) ^ d)
  obtain ⟨M₁, H₁⟩ := ScaleParameters.eventually_const_le_r_rpow K hα C
    (s := K.tau α / 16) (by positivity)
  obtain ⟨M₂, H₂⟩ := ScaleParameters.eventually_m_rpow_le_r_rpow K hα 1
    (s := K.tau α / 16) (by positivity)
  obtain ⟨M₃, H₃⟩ := ScaleParameters.eventually_const_le_r_rpow K hα (2 * 10 ^ 4)
    (s := 0.6 * K.tau α) (by positivity)
  refine ⟨max 40 (max M₁ (max M₂ M₃)), fun S hS n => ?_⟩
  have h40 : 40 ≤ S.mBase := (le_max_left _ _).trans hS
  have hS' := (le_max_right 40 _).trans hS
  have hC := H₁ S ((le_max_left _ _).trans hS') n
  have hm := H₂ S ((le_max_left _ _).trans ((le_max_right M₁ _).trans hS')) n
  have h06 := H₃ S ((le_max_right _ _).trans ((le_max_right M₁ _).trans hS')) n
  rw [Real.rpow_one] at hm
  have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
  have hr1 : 1 ≤ S.r n := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  obtain ⟨-, -, hL⟩ := exponent_facts S n
  have hLlow := bigL_ge_r_rpow S h40 n
  have hLpos : 0 < S.bigL n := by rw [hL]; positivity
  have hL1 : 1 ≤ S.bigL n := by rw [hL]; exact one_le_pow₀ (by norm_num)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = S.m (n + 1) - S.m n := ⟨_, rfl⟩
  rw [← hΔ]
  have hh : (3 * (Δ : ℝ) - 3) ≤ 4 * ((3 * Δ / 4 : ℕ) : ℝ) := by
    have h : 3 * Δ ≤ 4 * (3 * Δ / 4) + 3 := by omega
    have h' : (3 : ℝ) * Δ ≤ 4 * ((3 * Δ / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h
    linarith only [h']
  have hratio : (S.r n / (S.r n * 3 ^ (3 * Δ / 4))) ^ d ≤
      (3 : ℝ) ^ d * S.r n ^ (-(9 / 8 * K.tau α)) := by
    have e1 : S.r n / (S.r n * 3 ^ (3 * Δ / 4)) =
        (3 : ℝ) ^ (-((3 * Δ / 4 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      field_simp
    have e2 : ((3 : ℝ) ^ (-((3 * Δ / 4 : ℕ) : ℝ))) ^ d =
        (3 : ℝ) ^ (-((3 * Δ / 4 : ℕ) : ℝ) * d) := by
      rw [← Real.rpow_mul_natCast (by norm_num)]
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have h3 : (3 : ℝ) ^ (-((3 * Δ / 4 : ℕ) : ℝ) * d) ≤
        (3 : ℝ) ^ ((d : ℝ) + (Δ : ℝ) * (-(9 / 4))) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) d)
      have h2 := mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) Δ)
      have h4 := Nat.cast_nonneg (α := ℝ) d
      linarith only [h1, h2, h4]
    have e3 : (3 : ℝ) ^ ((d : ℝ) + (Δ : ℝ) * (-(9 / 4))) =
        (3 : ℝ) ^ d * S.bigL n ^ (-(9 / 4) : ℝ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast, hL, ← hΔ, ← Real.rpow_natCast (3 : ℝ) Δ,
        ← Real.rpow_mul (by norm_num)]
    have h5 : S.bigL n ^ (-(9 / 4) : ℝ) ≤ S.r n ^ (-(9 / 8 * K.tau α)) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr _) hLlow
        (show (-(9 / 4) : ℝ) ≤ 0 by norm_num)
      rw [← Real.rpow_mul hr.le] at h
      refine h.trans_eq ?_
      congr 1
      ring
    rw [e1, e2]
    exact h3.trans (e3 ▸ mul_le_mul_of_nonneg_left h5 (by positivity))
  have hcap : (S.capN (n + 8) : ℝ) ≤ max cap 0 * S.m n := by
    have h := capN_le_capConst_mul (d := d)
      ⟨K, ⟨1, one_pos, 1, one_pos, 1, le_rfl⟩, α, S, 0, 0⟩ n
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left cap 0) (Nat.cast_nonneg _))
  have hε : S.eps n = S.r n ^ (-K.tau α) / 10 ^ 4 := rfl
  have herr' : S.r n ^ (-(1.6 * K.tau α)) ≤ S.eps n / 2 := by
    have e : S.r n ^ (-(1.6 * K.tau α)) ≤ S.r n ^ (-K.tau α) / (2 * 10 ^ 4) := by
      have e : S.r n ^ (-K.tau α) =
          S.r n ^ (0.6 * K.tau α) * S.r n ^ (-(1.6 * K.tau α)) := by
        rw [← Real.rpow_add hr]
        congr 1
        ring
      have h := mul_le_mul_of_nonneg_right h06 (Real.rpow_nonneg hr.le (-(1.6 * K.tau α)))
      rw [← e] at h
      linarith only [h]
    rw [hε]
    refine e.trans_eq ?_
    ring
  have hmain : B * ((261 ^ d * S.capN (n + 8) : ℕ) : ℝ) *
      (S.r n / (S.r n * 3 ^ (3 * Δ / 4))) ^ d ≤ S.eps n / 2 := by
    have h1 : B * ((261 ^ d * S.capN (n + 8) : ℕ) : ℝ) ≤
        B * (261 : ℝ) ^ d * max cap 0 * S.m n := by
      push_cast
      have h := mul_le_mul_of_nonneg_left hcap
        (show 0 ≤ B * (261 : ℝ) ^ d by positivity)
      linarith only [h]
    have h2 := mul_le_mul h1 hratio (by
      refine pow_nonneg (div_nonneg hr.le ?_) _
      positivity) (by positivity)
    refine h2.trans ?_
    have h3 : B * (261 : ℝ) ^ d * max cap 0 * (S.m n : ℝ) *
        ((3 : ℝ) ^ d * S.r n ^ (-(9 / 8 * K.tau α))) =
        C * (S.m n : ℝ) * S.r n ^ (-(9 / 8 * K.tau α)) / (2 * 10 ^ 4) := by
      dsimp only [C]
      ring
    have hC0 : 0 ≤ C := by dsimp only [C]; positivity
    have h4 : C * (S.m n : ℝ) ≤ S.r n ^ (K.tau α / 16) * S.r n ^ (K.tau α / 16) :=
      mul_le_mul hC hm (Nat.cast_nonneg _) (Real.rpow_nonneg hr.le _)
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hr.le (-(9 / 8 * K.tau α)))
    have h6 : S.r n ^ (K.tau α / 16) * S.r n ^ (K.tau α / 16) *
        S.r n ^ (-(9 / 8 * K.tau α)) = S.r n ^ (-K.tau α) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      ring
    rw [h3, hε, div_div]
    refine div_le_div_of_nonneg_right (h5.trans_eq h6) (by norm_num) |>.trans_eq ?_
    ring
  linarith only [hmain, herr']

/-- The stopping exponent beats `ε_{n+1}/10³` (Section 10). -/
theorem eventually_stop (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ,
      S.r n ^ (-(7 * (K.upsilon α : ℝ) * K.delta1 α / 8)) ≤ S.eps (n + 1) / 10 ^ 3 ∧
      S.r n ^ (-(7 * (K.upsilon α : ℝ) * K.delta1 α / 8)) ≤ 1 := by
  have ht := K.tau_pos hα
  have hτ : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ1 : 0 < K.delta1 α := by
    have : (0 : ℝ) < d := by linarith only [hd']
    rw [K.delta1_eq]
    positivity
  have hδ : K.delta α = K.tau α * K.delta1 α / 16 := rfl
  have hδ0 : 0 < K.delta α := by
    rw [hδ]
    positivity
  have hU : 4 * 10 ^ 5 * (d : ℝ) / K.delta α ≤ (K.upsilon α : ℝ) := by
    refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
    unfold DimensionalConstants.upsilon
    exact le_max_left _ _
  have hUδ : 2 ≤ (K.upsilon α : ℝ) * K.delta1 α := by
    have h := (div_le_iff₀ hδ0).mp hU
    rw [hδ] at h
    have h1 : 0 ≤ (K.upsilon α : ℝ) * K.delta1 α := mul_nonneg (Nat.cast_nonneg _) hδ1.le
    have h2 := mul_le_mul_of_nonneg_left (show K.tau α ≤ 1 by linarith only [hτ]) h1
    linarith only [h, h2, hd']
  have hexp : (1 : ℝ) / 2 + 1.1 * K.tau α ≤ 7 * (K.upsilon α : ℝ) * K.delta1 α / 8 := by
    linarith only [hUδ, hτ]
  obtain ⟨M, H⟩ := ScaleParameters.eventually_const_le_r_rpow K hα (3 * 10 ^ 7)
    (s := 1 / 2) (by norm_num)
  refine ⟨M, fun S hS n => ?_⟩
  have h := H S hS n
  have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
  have hr1 : 1 ≤ S.r n := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith only [hexp, ht])⟩
  have h1 : S.r n ^ (-(7 * (K.upsilon α : ℝ) * K.delta1 α / 8)) ≤
      S.r n ^ (-(1 / 2) + -(1.1 * K.tau α)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hexp])
  have h2 : S.r n ^ (-(1 / 2) : ℝ) ≤ (3 * 10 ^ 7 : ℝ)⁻¹ := by
    rw [Real.rpow_neg hr.le]
    exact inv_anti₀ (by norm_num) h
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr.le (-(1.1 * K.tau α)))
  rw [← Real.rpow_add hr] at h3
  have h4 := eps_succ_lower S n
  refine h1.trans (h3.trans ?_)
  have e : (3 * 10 ^ 7 : ℝ)⁻¹ * S.r n ^ (-(1.1 * K.tau α)) =
      S.r n ^ (-(1.1 * K.tau α)) / (3 * 10 ^ 4) / 10 ^ 3 := by ring
  rw [e]
  exact div_le_div_of_nonneg_right h4 (by norm_num)

/-- The union bound of Step 4 (Section 10): `(4T)^d 4^d (2d)² · 2 exp(-N s²/(2 (14ε)²))
≤ exp(-r^{2δ₁}/2)` with `N = (L^{1/4}/5)^d` and `s = ε_{n+1}/(400 d)`. -/
theorem eventually_tail (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ,
      (4 * S.r (n + 1)) ^ d * ((4 : ℝ) ^ d * (2 * d) ^ 2 *
          (2 * Real.exp (-(((S.bigL n ^ (1 / 4 : ℝ) / 5) ^ d) *
            (S.eps (n + 1) / (400 * d)) ^ 2) / (2 * (14 * S.eps n) ^ 2)))) ≤
        Real.exp (-(S.r n ^ (2 * K.delta1 α) / 2)) := by
  have ht := K.tau_pos hα
  have hτ : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [hd']
  have hδ1 : 2 * K.delta1 α ≤ K.tau α / 8 := by
    rw [K.delta1_eq, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hd' ht.le
    linarith only [h, ht]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((5 : ℝ) ^ d * 62720000 * (d : ℝ) ^ 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = (12 : ℝ) ^ d * ((4 : ℝ) ^ d * (2 * d) ^ 2 * 2) := ⟨_, rfl⟩
  have hC01 : 1 ≤ C0 := by
    have h1 : (1 : ℝ) ≤ (12 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (2 * (d : ℝ)) ^ 2 := one_le_pow₀ (by linarith only [hd'])
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ d * (2 * d) ^ 2 * 2 := by
      have h := one_le_mul_of_one_le_of_one_le h2 h3
      linarith only [h]
    rw [hC0]
    exact one_le_mul_of_one_le_of_one_le h1 h4
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (Real.log C0 + 16 * d / K.tau α + 1 / 2) / c := ⟨_, rfl⟩
  obtain ⟨M₁, H₁⟩ := ScaleParameters.eventually_const_le_r_rpow K hα A
    (s := K.tau α / 8) (by positivity)
  refine ⟨max 40 M₁, fun S hS n => ?_⟩
  have h40 : 40 ≤ S.mBase := (le_max_left _ _).trans hS
  have hu := H₁ S ((le_max_right _ _).trans hS) n
  have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
  have hr1 : 1 ≤ S.r n := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  obtain ⟨u, hu'⟩ : ∃ u, u = S.r n ^ (K.tau α / 8) := ⟨_, rfl⟩
  rw [← hu'] at hu
  have hu1 : 1 ≤ u := by
    rw [hu']
    exact Real.one_le_rpow hr1 (by positivity)
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  obtain ⟨-, -, hL⟩ := exponent_facts S n
  have hLpos : 0 < S.bigL n := by rw [hL]; positivity
  have hL1 : 1 ≤ S.bigL n := by rw [hL]; exact one_le_pow₀ (by norm_num)
  have hLlow := bigL_ge_r_rpow S h40 n
  have hε : 0 < S.eps n := by unfold ScaleParameters.eps ScaleParameters.r; positivity
  -- the Hoeffding exponent
  have hexp : c * u ^ 2 ≤ ((S.bigL n ^ (1 / 4 : ℝ) / 5) ^ d *
      (S.eps (n + 1) / (400 * d)) ^ 2) / (2 * (14 * S.eps n) ^ 2) := by
    have e1 : ((S.bigL n ^ (1 / 4 : ℝ) / 5) ^ d *
        (S.eps (n + 1) / (400 * d)) ^ 2) / (2 * (14 * S.eps n) ^ 2) =
        c * (S.bigL n ^ ((d : ℝ) / 4 - 2 * K.tau α)) := by
      have h1 : (S.bigL n ^ (1 / 4 : ℝ)) ^ d = S.bigL n ^ ((d : ℝ) / 4) := by
        rw [← Real.rpow_mul_natCast hLpos.le]
        congr 1
        ring
      have h2 : (S.bigL n ^ (-K.tau α)) ^ 2 = S.bigL n ^ (-(2 * K.tau α)) := by
        rw [← Real.rpow_mul_natCast hLpos.le]
        congr 1
        push_cast
        ring
      have h3 : S.bigL n ^ ((d : ℝ) / 4 - 2 * K.tau α) =
          S.bigL n ^ ((d : ℝ) / 4) * S.bigL n ^ (-(2 * K.tau α)) := by
        rw [← Real.rpow_add hLpos, sub_eq_add_neg]
      rw [contr_eps_succ, div_pow, h1, div_pow, mul_pow, h2, h3, hc]
      field_simp
      ring
    have h4 : S.bigL n ^ (1 / 2 : ℝ) ≤ S.bigL n ^ ((d : ℝ) / 4 - 2 * K.tau α) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hd', hτ])
    have h5 : u ^ 2 ≤ S.bigL n ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hr.le _) hLlow
        (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_mul hr.le] at h
      refine le_trans (le_of_eq ?_) h
      rw [hu', ← Real.rpow_mul_natCast hr.le]
      congr 1
      push_cast
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (h5.trans h4) hc0.le
  have hT : S.r (n + 1) ≤ 3 * S.r n ^ 2 := by
    have h := contr_bigL_le S n
    have h2 : S.r n ^ (K.tau α / 2) ≤ S.r n := by
      conv_rhs => rw [← Real.rpow_one (S.r n)]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
    rw [radius_succ, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) hr.le
  have hpre : (4 * S.r (n + 1)) ^ d * ((4 : ℝ) ^ d * (2 * d) ^ 2 * 2) ≤
      C0 * S.r n ^ (2 * d) := by
    have hTpos : 0 ≤ S.r (n + 1) := by unfold ScaleParameters.r; positivity
    have h1 : (4 * S.r (n + 1)) ^ d ≤ (12 * S.r n ^ 2) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hT]) d
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [hC0, mul_pow, ← pow_mul]
    ring
  have hlog : Real.log C0 + 2 * d * Real.log (S.r n) + S.r n ^ (2 * K.delta1 α) / 2 ≤
      c * u ^ 2 := by
    have h1 : Real.log (S.r n) ≤ 8 * u / K.tau α := by
      have h := Real.log_le_sub_one_of_pos hu0
      have e : Real.log u = K.tau α / 8 * Real.log (S.r n) := by
        rw [hu', Real.log_rpow hr]
      rw [le_div_iff₀ ht]
      linarith only [h, e]
    have h2 : S.r n ^ (2 * K.delta1 α) ≤ u := by
      rw [hu']
      exact Real.rpow_le_rpow_of_exponent_le hr1 hδ1
    have h3 : Real.log C0 ≤ Real.log C0 * u :=
      le_mul_of_one_le_right (Real.log_nonneg hC01) hu1
    have h4 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * d by positivity)
    have e : 2 * (d : ℝ) * (8 * u / K.tau α) = 16 * d / K.tau α * u := by ring
    have h5 : Real.log C0 + 16 * d / K.tau α + 1 / 2 ≤ c * u := by
      have h := mul_le_mul_of_nonneg_left hu hc0.le
      rw [hA, mul_div_cancel₀ _ hc0.ne'] at h
      exact h
    have h6 := mul_le_mul_of_nonneg_right h5 hu0.le
    have e2 : c * u * u = c * u ^ 2 := by ring
    rw [e] at h4
    linarith only [h2, h3, h4, h6, e2]
  have hfinal : C0 * S.r n ^ (2 * d) * Real.exp (-(c * u ^ 2)) ≤
      Real.exp (-(S.r n ^ (2 * K.delta1 α) / 2)) := by
    have e : C0 * S.r n ^ (2 * d) = Real.exp (Real.log C0 + 2 * d * Real.log (S.r n)) := by
      rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le hC01)]
      congr 1
      rw [show (2 : ℝ) * d = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log hr]
    rw [e, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hlog])
  have hmono : Real.exp (-(((S.bigL n ^ (1 / 4 : ℝ) / 5) ^ d) *
      (S.eps (n + 1) / (400 * d)) ^ 2) / (2 * (14 * S.eps n) ^ 2)) ≤
      Real.exp (-(c * u ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div]
    exact neg_le_neg hexp
  refine le_trans ?_ hfinal
  have h := mul_le_mul hpre hmono (Real.exp_nonneg _) (by positivity)
  refine le_trans (le_of_eq ?_) h
  ring

end IsotropicDrift.Construction.ContrMean

end
