/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.DriftSummands
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Moments2.Scales
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Scale arithmetic for the sizes of the drift summands (Section 14)

"For `U ∈ 𝒬_k` we have `R_U ≤ 3 r_{k-1}^{1+τ/2}` and `4R_U ≥ r_{k-1}`; also
`μ̄_k ≤ r_{k-1}^{τ/4+4δ₁}` by Lemma `l.entrance`(b), and `α - 1 ≥ 16τ`."

* `mom8_scale_exp`: Lemma `l.entrance`(b) in the form `exp(B i + c) ≤ r_{i-1}^κ` (`i ≥ 1`);
* `mom8_mubar_size`: `|μ̄_i| r_i r_{i-1}^{-α} ≤ r_{i-1}^{-15τ}` for `i ≥ 1` at a large base
  exponent, for any `C_S ≥ 1` and any real `C_T`.
-/

public section

open Finset

namespace IsotropicDrift.Moments8

open IsotropicDrift.Moments7 IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem mom8_m_geometric (S : ScaleParameters K α) (n : ℕ) :
    (1 + K.tau α / 2) ^ n * (S.mBase : ℝ) ≤ S.m n := by
  have hτ := mom_tau_pos K S.one_lt_alpha
  have h := (Scales.exponent_iterate (m₀ := S.mBase) hτ.le 0 (n + 2) (by omega)).1
  rw [Nat.zero_add, ← mShifted_eq_exponent S (n + 2)] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h
  exact pow_le_pow_right₀ (by linarith only [hτ]) (by omega)

/-- `l.entrance`(b): `exp(B i + c) ≤ r_{i-1}^κ` for `i ≥ 1` once the base exponent is large. -/
theorem mom8_scale_exp (K : DimensionalConstants d) (hα : 1 < α) {B c κ : ℝ} (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → ∀ i : ℕ, 1 ≤ i →
      Real.exp (B * i + c) ≤ S.r (i - 1) ^ κ := by
  have hτ := mom_tau_pos K hα
  refine ⟨⌈(B + c) / κ⌉₊ + ⌈2 * B / (κ * K.tau α)⌉₊, fun S hS i hi => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hr := hierarchy_radius_pos S n
  have hb1 : (B + c) / κ ≤ (S.mBase : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ _).trans hS)
  have hb2 : 2 * B / (κ * K.tau α) ≤ (S.mBase : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_left _ _).trans hS)
  rw [div_le_iff₀ hκ] at hb1
  rw [div_le_iff₀ (mul_pos hκ hτ)] at hb2
  have hm : (1 + (n : ℝ) * (K.tau α / 2)) * (S.mBase : ℝ) ≤ Real.log (S.r n) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      ((mom8_m_geometric S n).trans (mom7_m_le_log S n))
    exact one_add_mul_le_pow (by linarith only [hτ]) n
  rw [Real.rpow_def_of_pos hr]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_left hm hκ.le
  have h2 := mul_le_mul_of_nonneg_right hb2 (Nat.cast_nonneg (α := ℝ) n)
  push_cast
  nlinarith only [h1, h2, hb1, hκ, hτ]

private theorem mom8_tau_le_alpha (K : DimensionalConstants d) (α : ℝ) :
    16 * K.tau α ≤ α - 1 := by
  have h : K.tau α ≤ (α - 1) / 16 := by
    unfold DimensionalConstants.tau
    exact (min_le_right _ _).trans (min_le_left _ _)
  linarith only [h]

private theorem mom8_delta1_le (K : DimensionalConstants d) (hd : 1 ≤ d) (hα : 1 < α) :
    0 < K.delta1 α ∧ 200 * K.delta1 α ≤ K.tau α := by
  have hτ := mom_tau_pos K hα
  have hn : (1 : ℝ) ≤ nSub d := by
    have : 1 ≤ nSub d := by unfold nSub; omega
    exact_mod_cast this
  have h200 : (0 : ℝ) < 200 * nSub d := by positivity
  refine ⟨div_pos hτ h200, ?_⟩
  unfold DimensionalConstants.delta1
  rw [mul_div_assoc', div_le_iff₀ h200]
  nlinarith only [hτ, hn]

/-- **`|μ̄_i| r_i r_{i-1}^{-α} ≤ r_{i-1}^{-15τ}`** for `i ≥ 1`, at a large base exponent: the sizes
of the summands of `μ̄_k X_k` (Section 14). -/
theorem mom8_mubar_size (K : DimensionalConstants d) (hd : 1 ≤ d) (hα : 1 < α) {CS : ℝ}
    (hCS : 1 ≤ CS) (CT : ℝ) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → ∀ i : ℕ, 1 ≤ i →
      |mom7MuBar S CS CT i| * S.r i * S.r (i - 1) ^ (-α) ≤ S.r (i - 1) ^ (-(15 * K.tau α)) := by
  have hτ := mom_tau_pos K hα
  obtain ⟨hδ, hδ'⟩ := mom8_delta1_le K hd hα
  have hD : (1 : ℝ) ≤ |CT| + 1 := by linarith only [abs_nonneg CT]
  have hlogD : 0 ≤ Real.log (|CT| + 1) := Real.log_nonneg hD
  have hlogc : 0 ≤ Real.log (6 * CS) := Real.log_nonneg (by linarith only [hCS])
  obtain ⟨N, hN⟩ := mom8_scale_exp K hα (B := 1 + Real.log (|CT| + 1))
    (c := Real.log (6 * CS)) (κ := K.tau α / 5) (by positivity)
  refine ⟨N, fun S hS i hi => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hr := hierarchy_radius_pos S n
  have hr1 := hierarchy_radius_one_le S n
  have hL0 : (0 : ℝ) < (mom7L S n : ℝ) := by
    exact_mod_cast mom7_one_le_L S n
  have hLup : (mom7L S n : ℝ) ≤ 3 * S.r n ^ (K.tau α / 2) := by
    rw [mom7_L_eq_bigL]; exact mom_ratio_upper S hα n
  have hLr : S.r (n + 1) = (mom7L S n : ℝ) * S.r n := (mom7_L_mul S n).symm
  -- the exponential factor
  have hA : 6 * ((n + 1 : ℕ) + 1 : ℝ) * |CT| ^ (n + 1) * CS ≤ S.r n ^ (K.tau α / 5) := by
    have hNn := hN S hS (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at hNn
    refine le_trans ?_ hNn
    have h1 : ((n + 1 : ℕ) + 1 : ℝ) ≤ Real.exp ((n + 1 : ℕ)) := by
      have := Real.add_one_le_exp (((n + 1 : ℕ) : ℝ))
      linarith only [this]
    have h2 : |CT| ^ (n + 1) ≤ Real.exp (Real.log (|CT| + 1) * (n + 1 : ℕ)) := by
      rw [Real.exp_mul, Real.exp_log (by linarith only [hD]), Real.rpow_natCast]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only []) _
    have h3 : 6 * CS = Real.exp (Real.log (6 * CS)) := (Real.exp_log (by linarith only [hCS])).symm
    calc 6 * ((n + 1 : ℕ) + 1 : ℝ) * |CT| ^ (n + 1) * CS
        = ((n + 1 : ℕ) + 1 : ℝ) * |CT| ^ (n + 1) * (6 * CS) := by ring
      _ ≤ Real.exp ((n + 1 : ℕ)) * Real.exp (Real.log (|CT| + 1) * (n + 1 : ℕ)) *
            Real.exp (Real.log (6 * CS)) := by
          rw [← h3]
          exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) le_rfl
            (by positivity) (by positivity)
      _ = Real.exp ((1 + Real.log (|CT| + 1)) * ((n + 1 : ℕ) : ℝ) + Real.log (6 * CS)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  set t := K.tau α with ht
  set δ := K.delta1 α with hδdef
  set r := S.r n with hrdef
  set L : ℝ := (mom7L S n : ℝ) with hLdef
  have hCS0 : 0 < CS := by linarith only [hCS]
  have hmu : |mom7MuBar S CS CT (n + 1)| =
      (((n + 1 : ℕ) + 1 : ℝ) * |CT| ^ (n + 1) * CS) * (L ^ (1 / 2 : ℝ) * r ^ (3 * δ)) := by
    have hm : mom7MuBar S CS CT (n + 1) =
        ((n + 1 : ℕ) + 1 : ℝ) * CT ^ (n + 1) * (CS * L ^ (1 / 2 : ℝ) * r ^ (3 * δ)) := by
      simp only [mom7MuBar, mom7Mu, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rfl
    rw [hm, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ) + 1),
      abs_of_nonneg (by positivity : 0 ≤ CS * L ^ (1 / 2 : ℝ) * r ^ (3 * δ))]
    ring
  have hL12 : L ^ (1 / 2 : ℝ) ≤ 2 * r ^ (t / 4) := by
    calc L ^ (1 / 2 : ℝ) ≤ (3 * r ^ (t / 2)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hL0.le hLup (by norm_num)
      _ = (3 : ℝ) ^ (1 / 2 : ℝ) * r ^ (t / 4) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
          ring_nf
      _ ≤ 2 * r ^ (t / 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
          rw [← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hexp : t / 4 + 3 * δ + t / 2 + 1 - α ≤ -(15 * t + t / 5) := by
    have := mom8_tau_le_alpha K α
    linarith only [this, hδ', hτ]
  have hinner : L ^ (1 / 2 : ℝ) * r ^ (3 * δ) * (S.r (n + 1)) * r ^ (-α) ≤
      6 * r ^ (-(15 * t + t / 5)) := by
    rw [hLr]
    calc L ^ (1 / 2 : ℝ) * r ^ (3 * δ) * (L * r) * r ^ (-α)
        ≤ (2 * r ^ (t / 4)) * r ^ (3 * δ) * ((3 * r ^ (t / 2)) * r) * r ^ (-α) := by
          gcongr
      _ = 6 * r ^ (t / 4 + 3 * δ + t / 2 + 1 - α) := by
          have e1 : r ^ (t / 4 + 3 * δ + t / 2 + 1 - α) =
              r ^ (t / 4) * r ^ (3 * δ) * r ^ (t / 2) * r * r ^ (-α) := by
            rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_add hr,
              Real.rpow_add hr, Real.rpow_one]
          rw [e1]; ring
      _ ≤ 6 * r ^ (-(15 * t + t / 5)) := by
          gcongr
  have hrt : r ^ (t / 5) * r ^ (-(15 * t + t / 5)) = r ^ (-(15 * t)) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  calc |mom7MuBar S CS CT (n + 1)| * S.r (n + 1) * r ^ (-α)
      = (((n + 1 : ℕ) + 1 : ℝ) * |CT| ^ (n + 1) * CS) *
          (L ^ (1 / 2 : ℝ) * r ^ (3 * δ) * (S.r (n + 1)) * r ^ (-α)) := by rw [hmu]; ring
    _ ≤ (((n + 1 : ℕ) + 1 : ℝ) * |CT| ^ (n + 1) * CS) * (6 * r ^ (-(15 * t + t / 5))) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (6 * ((n + 1 : ℕ) + 1 : ℝ) * |CT| ^ (n + 1) * CS) * r ^ (-(15 * t + t / 5)) := by ring
    _ ≤ r ^ (t / 5) * r ^ (-(15 * t + t / 5)) :=
        mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hr.le _)
    _ = _ := hrt

end IsotropicDrift.Moments8

end
