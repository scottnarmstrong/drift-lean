/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Entrance

/-!
# Scale inequality for the contact term

The contact term `10 (2 r_{k-8}^{-Υδ₁/2})^{1/2}` of Section 15 is at most half of
`r_k^{δ₁-τ}`, because `r_{k-8} ≥ 3^{-10} r_k^{1-4τ}` and `r_k^{τ/2} ≥ 60`.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem rpow_quarter_ge {r τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 128) (hr1 : 1 ≤ r)
    (h60 : 60 ≤ r ^ (τ / 2)) : (60 : ℝ) ^ (64 : ℕ) ≤ r ^ (1 / 4 : ℝ) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hexp : (64 : ℝ) ≤ 1 / (2 * τ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hτ1]
  calc
    (60 : ℝ) ^ (64 : ℕ) = (60 : ℝ) ^ (64 : ℝ) := by norm_num
    _ ≤ (60 : ℝ) ^ (1 / (2 * τ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ ≤ (r ^ (τ / 2)) ^ (1 / (2 * τ)) :=
      Real.rpow_le_rpow (by norm_num) h60 (by positivity)
    _ = r ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul hr0]
      congr 1
      field_simp
      norm_num

/-- Real-variable form of the contact-term estimate. -/
theorem contact_term_le_real {r r' τ δ U : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 128) (hδ : 0 < δ)
    (hU : 8 ≤ U * δ) (hr1 : 1 ≤ r) (h60 : 60 ≤ r ^ (τ / 2))
    (hr' : (3 : ℝ) ^ (-10 : ℝ) * r ^ (1 - 4 * τ) ≤ r') :
    10 * Real.sqrt (2 * r' ^ (-(U * δ / 2))) ≤ 1 / 2 * r ^ (δ - τ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hq := rpow_quarter_ge hτ hτ1 hr1 h60
  have hq' : (3 : ℝ) ^ (10 : ℝ) ≤ r ^ (1 / 4 : ℝ) := by
    refine le_trans ?_ hq
    norm_num
  -- `r' ≥ r^(1/2)`
  have hhalf : r ^ (1 / 2 : ℝ) ≤ r' := by
    refine le_trans ?_ hr'
    have h1 : r ^ (1 / 4 : ℝ) ≤ r ^ (1 / 2 - 4 * τ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ1, hδ])
    have h2 : (3 : ℝ) ^ (10 : ℝ) ≤ r ^ (1 / 2 - 4 * τ) := hq'.trans h1
    have hsplit : r ^ (1 - 4 * τ) = r ^ (1 / 2 : ℝ) * r ^ (1 / 2 - 4 * τ) := by
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    rw [hsplit]
    have h3 : (3 : ℝ) ^ (-10 : ℝ) * (3 : ℝ) ^ (10 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    calc
      r ^ (1 / 2 : ℝ) = r ^ (1 / 2 : ℝ) * ((3 : ℝ) ^ (-10 : ℝ) * (3 : ℝ) ^ (10 : ℝ)) := by
        rw [h3, mul_one]
      _ = (3 : ℝ) ^ (-10 : ℝ) * ((3 : ℝ) ^ (10 : ℝ) * r ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (3 : ℝ) ^ (-10 : ℝ) * (r ^ (1 / 2 : ℝ) * r ^ (1 / 2 - 4 * τ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hpow : r' ^ (-(U * δ / 2)) ≤ r ^ (-2 : ℝ) := by
    calc
      r' ^ (-(U * δ / 2)) ≤ (r ^ (1 / 2 : ℝ)) ^ (-(U * δ / 2)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0 _) hhalf
          (by linarith only [hU])
      _ = r ^ (-(U * δ / 4)) := by
        rw [← Real.rpow_mul hr0.le]
        congr 1
        ring
      _ ≤ r ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hU])
  have hsq : Real.sqrt (2 * r' ^ (-(U * δ / 2))) ≤ 2 * r ^ (-1 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (2 * r ^ (-1 : ℝ)) ^ 2 = 4 * r ^ (-2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (r ^ (-1 : ℝ)) 2, ← Real.rpow_mul hr0.le]
      norm_num
    rw [this]
    nlinarith only [hpow, Real.rpow_nonneg hr0.le (-2 : ℝ)]
  have hr34 : (40 : ℝ) ≤ r ^ (127 / 128 : ℝ) := by
    have : r ^ (1 / 4 : ℝ) ≤ r ^ (127 / 128 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    refine le_trans ?_ (hq.trans this)
    have : (40 : ℝ) ≤ 60 ^ (64 : ℕ) := by norm_num
    exact this
  have hlow : r ^ (-(1 / 128) : ℝ) ≤ r ^ (δ - τ) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ1, hδ])
  have hsplit : r ^ (-(1 / 128) : ℝ) = r ^ (-1 : ℝ) * r ^ (127 / 128 : ℝ) := by
    rw [← Real.rpow_add hr0]
    norm_num
  have hrm : 0 < r ^ (-1 : ℝ) := Real.rpow_pos_of_pos hr0 _
  calc
    10 * Real.sqrt (2 * r' ^ (-(U * δ / 2))) ≤ 10 * (2 * r ^ (-1 : ℝ)) := by linarith only [hsq]
    _ ≤ 1 / 2 * (r ^ (-1 : ℝ) * r ^ (127 / 128 : ℝ)) := by nlinarith only [hr34, hrm]
    _ ≤ 1 / 2 * r ^ (δ - τ) := by rw [← hsplit]; linarith only [hlow]

private theorem r_eq_radius {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (n : ℕ) : S.r n = Scales.radius (K.tau α) S.mBase (n + 2) := by
  have h (j : ℕ) : S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [ScaleParameters.mShifted, Scales.exponent, ih]
  simp only [ScaleParameters.r, ScaleParameters.m, Scales.radius, h]

/-- The contact term of Section 15 against `r_k^{δ₁-τ}`. -/
theorem contact_term_le {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (hd : 3 ≤ d) (hm : 40 ≤ S.mBase) {k : ℕ} (hk : 8 ≤ k)
    (h60 : 60 ≤ S.r k ^ (K.tau α / 2)) :
    10 * Real.sqrt (2 * S.r (k - 8) ^ (-((K.upsilon α : ℝ) * K.delta1 α / 2))) ≤
      1 / 2 * S.r k ^ (K.delta1 α - K.tau α) := by
  have hα := S.one_lt_alpha
  have hτ := K.tau_pos hα
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hδ : 0 < K.delta1 α := by
    rw [K.delta1_eq]
    positivity
  have hU : 8 ≤ (K.upsilon α : ℝ) * K.delta1 α := by
    obtain ⟨_, _, hUd, _, _, _, _, hUe, hf, _⟩ := K.upsilon_bounds hd hα
    have hτ1 := (K.tau_bounds (α := α)).1
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hτinv : (128 : ℝ) ≤ (K.tau α)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hτ]
      simpa using hτ1
    have hUδ : 1 ≤ (K.upsilon α : ℝ) * K.delta α := by nlinarith only [hUd, hd3]
    rw [hUe]
    nlinarith only [hUδ, hτinv]
  have hr1 : 1 ≤ S.r k := one_le_pow₀ (by norm_num)
  have hent := (Scales.entrance_a hτ (K.tau_bounds (α := α)).1 hm).2.1 (k + 2) (by omega)
  have hidx : k + 2 - 8 = k - 8 + 2 := by omega
  rw [hidx, ← r_eq_radius, ← r_eq_radius] at hent
  exact contact_term_le_real hτ (K.tau_bounds (α := α)).1 hδ hU hr1 h60 hent.1

/-- `Υ ≥ 2`. -/
theorem two_le_upsilon (K : DimensionalConstants d) {α : ℝ} (hd : 3 ≤ d) (hα : 1 < α) :
    2 ≤ K.upsilon α := by
  have hτ := K.tau_pos hα
  have hτ1 := (K.tau_bounds (α := α)).1
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨_, _, hUd, _⟩ := K.upsilon_bounds hd hα
  have hδ : K.delta α ≤ 1 / 1000 := by
    rw [K.delta_eq]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hτ1, hτ, hd3]
  have hδ0 : 0 < K.delta α := by
    rw [K.delta_eq]
    positivity
  have hU : (2 : ℝ) ≤ K.upsilon α := by
    by_contra h
    push Not at h
    nlinarith only [hUd, hδ, hδ0, h, hd3]
  exact_mod_cast hU

end IsotropicDrift.Construction

end
