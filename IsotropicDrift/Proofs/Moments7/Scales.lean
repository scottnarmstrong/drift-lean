/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Proofs.Moments7.Envelope
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
public import IsotropicDrift.Frozen.Defs.NSub
import Mathlib.Analysis.Complex.ExponentialBounds
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Moments2.Scales
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The base-scale conditions of Steps 7–9 (Section 14)

The level ratios `L_j = r_{j+1}/r_j` as natural numbers, and: for a large base exponent the
inequality for the first cells of dense cubes, the list conditions of Step 8 (including
`log r_0 ≥ 64·67^d A'(1+2/τ)/(Υδ₁)`) and the last comparison of Step 9; for small `η` the weights
of the drift lists.
-/

public section

open Filter Finset
open scoped Topology

namespace IsotropicDrift.Moments7

open IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- The level ratio `L_j = r_{j+1}/r_j`, a natural number. -/
@[expose] noncomputable def mom7L (S : ScaleParameters K α) (j : ℕ) : ℕ :=
  3 ^ (S.m (j + 1) - S.m j)

/-- `L_j` is positive. -/
theorem mom7_one_le_L (S : ScaleParameters K α) (j : ℕ) : 1 ≤ mom7L S j :=
  Nat.one_le_pow _ _ (by norm_num)

private theorem mom7_m_eq (S : ScaleParameters K α) (n : ℕ) :
    S.m n = Scales.exponent (K.tau α) S.mBase (n + 2) :=
  mShifted_eq_exponent S (n + 2)

/-- `m_n ≥ m_{-2} + n + 2`. -/
theorem mom7_m_lower (S : ScaleParameters K α) (n : ℕ) : S.mBase + (n + 2) ≤ S.m n := by
  rw [mom7_m_eq]
  exact Scales.base_add_le_exponent (mom_tau_pos K S.one_lt_alpha) S.one_le_mBase _

/-- `L_j r_j = r_{j+1}`. -/
theorem mom7_L_mul (S : ScaleParameters K α) (j : ℕ) :
    (mom7L S j : ℝ) * S.r j = S.r (j + 1) := by
  have h : S.m j ≤ S.m (j + 1) := by
    rw [mom7_m_eq, mom7_m_eq]
    exact (Scales.exponent_strictMono (mom_tau_pos K S.one_lt_alpha) S.one_le_mBase).monotone
      (by omega)
  unfold mom7L ScaleParameters.r
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel h]

/-- `L_j` is the ratio of the scales. -/
theorem mom7_L_eq_bigL (S : ScaleParameters K α) (j : ℕ) : (mom7L S j : ℝ) = S.bigL j := by
  rw [ScaleParameters.bigL, eq_div_iff (hierarchy_radius_pos S j).ne', mom7_L_mul]

private theorem mom7_one_le_log_three : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact Real.exp_one_lt_d9.le.trans (by norm_num)

/-- `log r_n = m_n log 3 ≥ m_n`. -/
theorem mom7_m_le_log (S : ScaleParameters K α) (n : ℕ) : (S.m n : ℝ) ≤ Real.log (S.r n) := by
  rw [ScaleParameters.r, Real.log_pow]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) mom7_one_le_log_three

/-- `r_n ≥ 3`. -/
theorem mom7_three_le_r (S : ScaleParameters K α) (n : ℕ) : 3 ≤ S.r n := by
  have h := mom7_m_lower S n
  unfold ScaleParameters.r
  exact le_self_pow₀ (by norm_num) (by omega)

/-- `Υδ₁ ≥ 4·10⁵ d`. -/
theorem mom7_upsilon_delta1 (K : DimensionalConstants d) (hd : 3 ≤ d) (hα : 1 < α) :
    0 < K.delta1 α ∧ 4 * 10 ^ 5 * (d : ℝ) ≤ (K.upsilon α : ℝ) * K.delta1 α := by
  have hτ := mom_tau_pos K hα
  have hτ' := mom_tau_le K α
  have hn : (0 : ℝ) < nSub d := by
    have : 0 < nSub d := by unfold nSub; omega
    exact_mod_cast this
  have hδ1 : 0 < K.delta1 α := div_pos hτ (mul_pos (by norm_num) hn)
  have hδ : 0 < K.delta α := div_pos (mul_pos hτ hδ1) (by norm_num)
  refine ⟨hδ1, ?_⟩
  have h1 : 4 * 10 ^ 5 * (d : ℝ) / K.delta α ≤ (K.upsilon α : ℝ) := by
    refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
    unfold DimensionalConstants.upsilon
    exact le_max_left _ _
  rw [div_le_iff₀ hδ] at h1
  have h2 : K.delta α ≤ K.delta1 α := by
    unfold DimensionalConstants.delta
    rw [div_le_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_right (show K.tau α ≤ 16 by linarith only [hτ']) hδ1.le
    linarith only [this]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

private theorem mom7_log_le_two_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h
  linarith only [h]

/-- The first cells of a dense cube (Section 14):
`2d log(3L_{i-1}) + 2d(log r_{i-1} + 2i) ≤ L_{i-1}/(100√d)` at a large base exponent. -/
theorem mom7_scale_dense (K : DimensionalConstants d) (hd : 3 ≤ d) (hα : 1 < α) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → ∀ i, 1 ≤ i →
      2 * (d : ℝ) * Real.log (3 * (mom7L S (i - 1) : ℝ)) +
        2 * d * (Real.log (S.r (i - 1)) + 2 * i) ≤
        (mom7L S (i - 1) : ℝ) / (100 * Real.sqrt d) := by
  have hτ := mom_tau_pos K hα
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set C : ℝ := 100 * Real.sqrt d * (8 * d + 24 * d / K.tau α) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨⌈2 * C ^ 2 / K.tau α⌉₊, fun S hS i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set l : ℝ := (mom7L S j : ℝ) with hl
  have hl1 : 1 ≤ l := by
    rw [hl]
    exact_mod_cast mom7_one_le_L S j
  have hl0 : 0 < l := lt_of_lt_of_le one_pos hl1
  have hr0 := hierarchy_radius_pos S j
  have hlow : S.r j ^ (K.tau α / 2) ≤ l := by
    rw [hl, mom7_L_eq_bigL]
    exact mom_ratio_lower S hα j
  have hm := mom7_m_lower S j
  have hlog := mom7_m_le_log S j
  have hsq : C ≤ Real.sqrt l := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hlow)
    have hbase : 2 * C ^ 2 / K.tau α ≤ (S.m j : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show _ ≤ S.m j by omega))
    rw [div_le_iff₀ hτ] at hbase
    have h1 : (S.m j : ℝ) * (K.tau α / 2) ≤ Real.log (S.r j) * (K.tau α / 2) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    rw [Real.rpow_def_of_pos hr0]
    have h2 := Real.add_one_le_exp (Real.log (S.r j) * (K.tau α / 2))
    linarith only [hbase, h1, h2]
  have hlogl := mom7_log_le_two_sqrt hl0
  have hs1 : 1 ≤ Real.sqrt l := Real.one_le_sqrt.2 hl1
  have h3 : Real.log (3 * l) ≤ 4 * Real.sqrt l := by
    rw [Real.log_mul (by norm_num) hl0.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith only [this, hlogl, hs1]
  have hri : Real.log (S.r j) + 2 * ((j + 1 : ℕ) : ℝ) ≤ 3 * Real.log (S.r j) := by
    have : ((j + 1 : ℕ) : ℝ) ≤ (S.m j : ℝ) := by
      exact_mod_cast (show j + 1 ≤ S.m j by omega)
    linarith only [this, hlog]
  have h4 : Real.log (S.r j) * (K.tau α / 2) ≤ 2 * Real.sqrt l := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hr0 _) hlow
    rw [Real.log_rpow hr0] at this
    linarith only [this, hlogl]
  have h5 : Real.log (S.r j) ≤ 4 * Real.sqrt l / K.tau α := by
    rw [le_div_iff₀ hτ]
    linarith only [h4]
  have h6 : 2 * (d : ℝ) * Real.log (3 * l) +
      2 * d * (Real.log (S.r j) + 2 * ((j + 1 : ℕ) : ℝ)) ≤
        (8 * d + 24 * d / K.tau α) * Real.sqrt l := by
    have a := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * (d : ℝ) by positivity)
    have b := mul_le_mul_of_nonneg_left (hri.trans (mul_le_mul_of_nonneg_left h5 (by norm_num)))
      (show 0 ≤ 2 * (d : ℝ) by positivity)
    have e : (8 * d + 24 * d / K.tau α) * Real.sqrt l =
        2 * (d : ℝ) * (4 * Real.sqrt l) + 2 * d * (3 * (4 * Real.sqrt l / K.tau α)) := by
      ring
    linarith only [a, b, e]
  refine h6.trans ?_
  have hsd : 0 < 100 * Real.sqrt d := by
    have := Real.sqrt_pos.2 hd0
    positivity
  rw [le_div_iff₀ hsd]
  have h7 := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg l)
  rw [Real.mul_self_sqrt hl0.le, hC] at h7
  linarith only [h7]

/-- The mark lists (Section 14): `(4L_h+2)^d r_h^{-3Υδ₁/8} ≤ 10⁻³`. -/
theorem mom7_scale_region (K : DimensionalConstants d) (hd : 3 ≤ d) (hα : 1 < α) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → ∀ h,
      (4 * (mom7L S h : ℝ) + 2) ^ d *
        (S.r h) ^ (-(3 * (K.upsilon α : ℝ) * K.delta1 α / 8)) ≤ 1 / 10 ^ 3 := by
  obtain ⟨N, hN⟩ := hierarchy_scale_threshold (K := K) hα 140 (by norm_num) 1 one_pos
  obtain ⟨_, hU⟩ := mom7_upsilon_delta1 K hd hα
  refine ⟨N, fun S hS h => ?_⟩
  have hr : 140 ≤ S.r h := by
    have := hN S hS h
    rwa [Real.rpow_one] at this
  have hr0 : 0 < S.r h := lt_of_lt_of_le (by norm_num) hr
  have hr1 : 1 ≤ S.r h := le_trans (by norm_num) hr
  have hL : (mom7L S h : ℝ) ≤ 3 * S.r h := by
    rw [mom7_L_eq_bigL]
    refine (mom_ratio_upper S hα h).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hτ' := mom_tau_le K α
    exact (Real.rpow_le_rpow_of_exponent_le hr1
      (show K.tau α / 2 ≤ 1 by linarith only [hτ'])).trans_eq (Real.rpow_one _)
  have h1 : (4 * (mom7L S h : ℝ) + 2) ^ d ≤ (14 * S.r h) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hL, hr1]) d
  have h2 : (S.r h) ^ (-(3 * (K.upsilon α : ℝ) * K.delta1 α / 8)) ≤ ((S.r h) ^ (2 * d))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr0.le]
    refine Real.rpow_le_rpow_of_exponent_le hr1 (neg_le_neg ?_)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    push_cast
    linarith only [hU, hd0]
  refine (mul_le_mul h1 h2 (Real.rpow_nonneg hr0.le _) (by positivity)).trans ?_
  have h3 : (14 * S.r h) ^ d * ((S.r h) ^ (2 * d))⁻¹ = (14 / S.r h) ^ d := by
    rw [two_mul, pow_add, div_pow, mul_pow]
    have : (S.r h) ^ d ≠ 0 := pow_ne_zero _ hr0.ne'
    field_simp
  have h4 : 14 / S.r h ≤ 1 / 10 := by
    rw [div_le_div_iff₀ hr0 (by norm_num)]
    linarith only [hr]
  rw [h3]
  refine (pow_le_pow_left₀ (div_nonneg (by norm_num) hr0.le) h4 d).trans ?_
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd).trans_eq ?_
  norm_num

private theorem mom7_m_geometric (S : ScaleParameters K α) (n : ℕ) :
    (1 + K.tau α / 2) ^ n * (S.mBase : ℝ) ≤ S.m n := by
  have hτ := mom_tau_pos K S.one_lt_alpha
  have h := (Scales.exponent_iterate (m₀ := S.mBase) hτ.le 0 (n + 2) (by omega)).1
  rw [Nat.zero_add, ← mom7_m_eq] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h
  exact pow_le_pow_right₀ (by linarith only [hτ]) (by omega)

/-- The list weights of the marks (Section 14): `∑_h ϑ_h ≤ 1/4` once
`m_{-2} ≥ 64·67^d A'(1+2/τ)/(Υδ₁)`. -/
theorem mom7_scale_theta (K : DimensionalConstants d) (hd : 3 ≤ d) (hα : 1 < α)
    {A' : ℝ} (hA : 0 ≤ A') :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → ∀ n,
      ∑ h ∈ range n, 16 * 67 ^ d * A' /
        ((K.upsilon α : ℝ) * K.delta1 α * Real.log ((3 : ℝ) ^ S.m h)) ≤ 1 / 4 := by
  have hτ := mom_tau_pos K hα
  obtain ⟨_, hU⟩ := mom7_upsilon_delta1 K hd hα
  set P : ℝ := (K.upsilon α : ℝ) * K.delta1 α with hP
  have hP0 : 0 < P := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    exact lt_of_lt_of_le (by positivity) hU
  refine ⟨⌈64 * 67 ^ d * A' * (1 + 2 / K.tau α) / P⌉₊, fun S hS n => ?_⟩
  have hm0 : (0 : ℝ) < S.mBase := by exact_mod_cast S.one_le_mBase
  set q : ℝ := (1 + K.tau α / 2)⁻¹ with hq
  have hg : 0 < 1 + K.tau α / 2 := by linarith only [hτ]
  have hq0 : 0 ≤ q := inv_nonneg.2 hg.le
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith only [hτ])
  set c : ℝ := 16 * 67 ^ d * A' / (P * S.mBase) with hc
  have hc0 : 0 ≤ c := by positivity
  have hterm (h : ℕ) : 16 * 67 ^ d * A' / (P * Real.log ((3 : ℝ) ^ S.m h)) ≤ c * q ^ h := by
    have h1 : (1 + K.tau α / 2) ^ h * (S.mBase : ℝ) ≤ Real.log ((3 : ℝ) ^ S.m h) :=
      (mom7_m_geometric S h).trans (mom7_m_le_log S h)
    have h2 : 0 < (1 + K.tau α / 2) ^ h * (S.mBase : ℝ) := mul_pos (pow_pos hg _) hm0
    have e : c * q ^ h =
        16 * 67 ^ d * A' / (P * ((1 + K.tau α / 2) ^ h * (S.mBase : ℝ))) := by
      rw [hc, hq, inv_pow]
      have := hP0.ne'
      have := hm0.ne'
      have := (pow_pos hg h).ne'
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hP0 h2)
      (mul_le_mul_of_nonneg_left h1 hP0.le)
  refine (sum_le_sum fun h _ => hterm h).trans ?_
  rw [← mul_sum]
  have hgeo : ∑ h ∈ range n, q ^ h ≤ 1 + 2 / K.tau α := by
    refine ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _
      fun _ _ => pow_nonneg hq0 _).trans_eq ?_
    rw [tsum_geometric_of_lt_one hq0 hq1, hq]
    have := hτ.ne'
    have := hg.ne'
    have e : 1 - (1 + K.tau α / 2)⁻¹ = (K.tau α / 2) / (1 + K.tau α / 2) := by
      field_simp
      ring
    rw [e, inv_div]
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left hgeo hc0).trans ?_
  have hbase : 64 * 67 ^ d * A' * (1 + 2 / K.tau α) / P ≤ (S.mBase : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hS)
  rw [div_le_iff₀ hP0] at hbase
  rw [hc, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hP0 hm0)]
  linarith only [hbase]

/-- `∑_{j<n} r_j^{-s} ≤ 1` at a large base exponent. -/
theorem mom7_scale_sum (K : DimensionalConstants d) {s : ℝ} (hs : 0 < s) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → ∀ n,
      ∑ j ∈ range n, (S.r j) ^ (-s) ≤ 1 := by
  set q : ℝ := (3 : ℝ) ^ (-s) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 hs)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - q by linarith only [hq1]) hq1
  refine ⟨N, fun S hS n => ?_⟩
  have hterm (j : ℕ) : (S.r j) ^ (-s) ≤ q ^ N * q ^ j := by
    have h : (S.r j) ^ (-s) = q ^ S.m j := by
      rw [ScaleParameters.r, hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((3 : ℝ) ^ (-s)), ← Real.rpow_mul (by norm_num), mul_comm]
    rw [h, ← pow_add]
    have := mom7_m_lower S j
    exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  refine (sum_le_sum fun j _ => hterm j).trans ?_
  rw [← mul_sum]
  have hgeo : ∑ j ∈ range n, q ^ j ≤ (1 - q)⁻¹ :=
    ((summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _
      fun _ _ => pow_nonneg hq0.le _).trans_eq (tsum_geometric_of_lt_one hq0.le hq1)
  refine (mul_le_mul_of_nonneg_left hgeo (pow_nonneg hq0.le _)).trans ?_
  rw [← div_eq_mul_inv, div_le_one (by linarith only [hq1])]
  exact hN.le

/-- The last comparison of Step 9 (Section 14):
`(3r_b)^{12d+1} e^{2A(2I+1)+1} ≤ r_{b-9}^{Υδ₁/4}`, `b = k + 5`, `I = k + 1`. -/
theorem mom7_scale_chain (K : DimensionalConstants d) (hd : 3 ≤ d) (hα : 1 < α)
    (A : ℝ) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → ∀ k, 4 ≤ k →
      (3 * S.r (k + 5)) ^ (12 * d + 1) *
        Real.exp (2 * A * (2 * ((k + 1 : ℕ) : ℝ) + 1) + 1) ≤
        S.r (k - 4) ^ ((K.upsilon α : ℝ) * K.delta1 α / 4) := by
  have hτ := mom_tau_pos K hα
  obtain ⟨_, hU⟩ := mom7_upsilon_delta1 K hd hα
  set P : ℝ := (K.upsilon α : ℝ) * K.delta1 α with hP
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hU
  refine ⟨max 40 (max ⌈8 * (22 * A + 1) / P⌉₊ ⌈64 * A / (P * K.tau α)⌉₊),
    fun S hS k hk => ?_⟩
  simp only [max_le_iff] at hS
  obtain ⟨h40, h1, h2⟩ := hS
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  rw [Nat.add_sub_cancel]
  have hrj := hierarchy_radius_pos S j
  have hrb := hierarchy_radius_pos S (j + 4 + 5)
  set X := Real.log (S.r j) with hX
  have h3 : 3 ≤ S.r j := mom7_three_le_r S j
  have hlog3 : Real.log 3 ≤ X := Real.log_le_log (by norm_num) h3
  have hX0 : 0 ≤ X := le_trans (Real.log_nonneg (by norm_num)) hlog3
  have hcomp : (S.m (j + 4 + 5) : ℝ) ≤ 1.33 * (S.m j : ℝ) := by
    have h := (Scales.entrance_a (τ := K.tau α) (m₀ := S.mBase) hτ (mom_tau_le K α)
      h40).2.2 (j + 10) (j + 2) (by omega) (by omega)
    rw [mom7_m_eq, mom7_m_eq]
    exact h.le
  have hXb : Real.log (S.r (j + 4 + 5)) ≤ 1.33 * X := by
    rw [hX, ScaleParameters.r, ScaleParameters.r, Real.log_pow, Real.log_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcomp (Real.log_nonneg (by norm_num))
  have hfirst : ((12 * d + 1 : ℕ) : ℝ) * Real.log (3 * S.r (j + 4 + 5)) ≤ P / 8 * X := by
    rw [Real.log_mul (by norm_num) hrb.ne']
    have h4 : Real.log 3 + Real.log (S.r (j + 4 + 5)) ≤ 2.33 * X := by
      linarith only [hlog3, hXb]
    have h5 : 0 ≤ Real.log 3 + Real.log (S.r (j + 4 + 5)) :=
      add_nonneg (Real.log_nonneg (by norm_num))
        (Real.log_nonneg (hierarchy_radius_one_le S _))
    have h6 : ((12 * d + 1 : ℕ) : ℝ) ≤ 13 * d := by
      push_cast
      linarith only [hd1]
    have h7 := mul_le_mul h6 h4 h5 (by positivity)
    have h8 : 248 * (d : ℝ) ≤ P := by linarith only [hU, hd1]
    have h9 := mul_le_mul_of_nonneg_right h8 hX0
    have h10 : 0 ≤ (d : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX0
    linarith only [h7, h9, h10]
  have hsecond : 2 * A * (2 * ((j + 4 + 1 : ℕ) : ℝ) + 1) + 1 ≤ P / 8 * X := by
    have hm : (1 + (j : ℝ) * (K.tau α / 2)) * (S.mBase : ℝ) ≤ X := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
        ((mom7_m_geometric S j).trans (mom7_m_le_log S j))
      exact one_add_mul_le_pow (by linarith only [hτ]) j
    have hb1 : 8 * (22 * A + 1) / P ≤ (S.mBase : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hb2 : 64 * A / (P * K.tau α) ≤ (S.mBase : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h2)
    rw [div_le_iff₀ hP0] at hb1
    rw [div_le_iff₀ (mul_pos hP0 hτ)] at hb2
    have h4 := mul_le_mul_of_nonneg_left hm (show 0 ≤ P / 8 by positivity)
    have h5 := mul_le_mul_of_nonneg_right hb2 (Nat.cast_nonneg (α := ℝ) j)
    push_cast
    linarith only [h4, h5, hb1]
  rw [Real.rpow_def_of_pos hrj, ← hX,
    ← Real.exp_log (pow_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hrb) (12 * d + 1)),
    Real.log_pow, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith only [hfirst, hsecond]

/-- The `Γ₁` sizes of the drift summands (Section 14): `σ_0 = C η r_0` for the
base summands and `σ_i = C η r_{i-1}^{-15τ}` for `i ≥ 1` (the root summands are `σ_I`). -/
@[expose] noncomputable def mom7Sigma (S : ScaleParameters K α) (C η : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then C * η * S.r 0 else C * η * S.r (i - 1) ^ (-(15 * K.tau α))

/-- For small `η` the drift lists have total weight at most `1/4` and `6Υσ ≤ 10⁻³`
(Section 14). -/
theorem mom7_eta_small (S : ScaleParameters K α) {C : ℝ} (hC : 0 < C) {p : ℝ} (hp : 0 ≤ p)
    (hsum : ∀ n, ∑ j ∈ range n, S.r j ^ (-(15 * K.tau α)) ≤ 1) (d' : ℕ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ k,
      (∀ i ≤ k + 1, 0 < mom7Sigma S C η i) ∧
      (∀ i ≤ k + 1, 6 * p * mom7Sigma S C η i ≤ 1 / 10 ^ 3) ∧
      4 * p * ((6 : ℝ) ^ d' * (∑ i ∈ range (k + 1), mom7Sigma S C η i) +
        5 * mom7Sigma S C η (k + 1)) ≤ 1 / 4 := by
  have hr0 := hierarchy_radius_pos S 0
  set Q : ℝ := 4 * p * C * ((6 : ℝ) ^ d' * (S.r 0 + 1) + 5) + 6 * p * C * (S.r 0 + 1) + 1 with hQ
  have hQ1 : 0 ≤ 4 * p * C * ((6 : ℝ) ^ d' * (S.r 0 + 1) + 5) := by positivity
  have hQ2 : 0 ≤ 6 * p * C * (S.r 0 + 1) := by positivity
  have hQ0 : 0 < Q := by rw [hQ]; linarith only [hQ1, hQ2]
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η ≤ 1 / (10 ^ 3 * Q) := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_le_nhds (div_pos one_pos (mul_pos (by norm_num) hQ0)))
  filter_upwards [hev] with η ⟨hη, hηQ⟩
  intro k
  have hηQ' : η * Q ≤ 1 / 10 ^ 3 := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hQ0)] at hηQ
    linarith only [hηQ]
  have hpow (j : ℕ) : S.r j ^ (-(15 * K.tau α)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hierarchy_radius_one_le S j)
      (by have := mom_tau_pos K S.one_lt_alpha; linarith only [this])
  have hCη : 0 < C * η := mul_pos hC hη
  have hpos (i : ℕ) : 0 < mom7Sigma S C η i := by
    unfold mom7Sigma
    split
    · exact mul_pos hCη hr0
    · exact mul_pos hCη (Real.rpow_pos_of_pos (hierarchy_radius_pos S _) _)
  have hle (i : ℕ) : mom7Sigma S C η i ≤ C * η * (S.r 0 + 1) := by
    unfold mom7Sigma
    split
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hCη.le
    · refine mul_le_mul_of_nonneg_left ((hpow _).trans ?_) hCη.le
      exact le_add_of_nonneg_left hr0.le
  refine ⟨fun i _ => hpos i, fun i _ => ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (hle i) (by positivity)).trans (le_trans ?_ hηQ')
    have h : 6 * p * C * (S.r 0 + 1) ≤ Q := by rw [hQ]; linarith only [hQ1]
    have := mul_le_mul_of_nonneg_left h hη.le
    linarith only [this]
  · have hsumσ : ∑ i ∈ range (k + 1), mom7Sigma S C η i ≤ C * η * (S.r 0 + 1) := by
      rw [sum_range_succ']
      have h1 : ∑ i ∈ range k, mom7Sigma S C η (i + 1) ≤ C * η * 1 := by
        have e : ∀ i ∈ range k, mom7Sigma S C η (i + 1) =
            C * η * S.r i ^ (-(15 * K.tau α)) := fun i _ => by
          simp only [mom7Sigma, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [sum_congr rfl e, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum k) hCη.le
      have h2 : mom7Sigma S C η 0 = C * η * S.r 0 := ite_eq_left rfl
      rw [h2]
      linarith only [h1]
    have hlast : mom7Sigma S C η (k + 1) ≤ C * η := by
      have e : mom7Sigma S C η (k + 1) = C * η * S.r k ^ (-(15 * K.tau α)) := by
        simp only [mom7Sigma, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [e]
      exact mul_le_of_le_one_right hCη.le (hpow k)
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hsumσ (pow_nonneg (by norm_num) d' :
      (0 : ℝ) ≤ 6 ^ d')) (mul_le_mul_of_nonneg_left hlast (by norm_num : (0 : ℝ) ≤ 5))
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have h : 4 * p * C * ((6 : ℝ) ^ d' * (S.r 0 + 1) + 5) ≤ Q := by
      rw [hQ]; linarith only [hQ2]
    have h2 := mul_le_mul_of_nonneg_left h hη.le
    have h3 : (1 : ℝ) / 10 ^ 3 ≤ 1 / 4 := by norm_num
    linarith only [h2, hηQ', h3]

end IsotropicDrift.Moments7

end
