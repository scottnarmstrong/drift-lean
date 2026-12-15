/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The radius iteration of the supremum bound

Pure real analysis behind the `Supremum` paragraph of Step 6 of `p.update`
(Section 11).  With `F ρ` the supremum of `|u|` over `V_ρ`, the one-step estimate
`F ρ ≤ ½ F ρ' + C₀ (ρ' - ρ)^{-e} X` for `1.8 ≤ ρ < ρ' ≤ 2` (`e = d/q`) iterates along
`ρ_i = 2 - 0.2 μ^i`, `μ = 2^{-1/(2e)}` (`= 2^{-q/(2d)}`), giving
`F 1.8 ≤ C C₀ X + 2^{-N} F 2` for every `N`.  The values are in `[0, ∞]`.
-/

public section

open scoped ENNReal

namespace IsotropicDrift.UpdateOverlap

/-- The radii `ρ_i = 2 - 0.2 μ^i`. -/
@[expose] noncomputable def overlapRadius (μ : ℝ) (i : ℕ) : ℝ := 2 - 1 / 5 * μ ^ i

/-- The ratio `μ = 2^{-1/(2e)}`, `e = d/q`. -/
@[expose] noncomputable def overlapRatio (e : ℝ) : ℝ := (2 : ℝ) ^ (-(1 / (2 * e)))

/-- The constant of the geometric sum, depending on `e` only. -/
@[expose] noncomputable def overlapIterConst (e : ℝ) : ℝ :=
  4 * (1 / 5 * (1 - overlapRatio e)) ^ (-e)

/-- The unrolled recursion `f 0 ≤ ∑_{i<N} 2^{-i} g i + 2^{-N} f N`. -/
theorem overlap_unroll (f g : ℕ → ℝ≥0∞) (N : ℕ) (h : ∀ i < N, f i ≤ 2⁻¹ * f (i + 1) + g i) :
    f 0 ≤ ∑ i ∈ Finset.range N, 2⁻¹ ^ i * g i + 2⁻¹ ^ N * f N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hN : 2⁻¹ ^ N * f N ≤ 2⁻¹ ^ N * g N + 2⁻¹ ^ (N + 1) * f (N + 1) :=
      calc 2⁻¹ ^ N * f N ≤ 2⁻¹ ^ N * (2⁻¹ * f (N + 1) + g N) := by gcongr; exact h N (Nat.lt_succ_self N)
        _ = 2⁻¹ ^ N * g N + 2⁻¹ ^ (N + 1) * f (N + 1) := by rw [pow_succ]; ring
    calc f 0 ≤ ∑ i ∈ Finset.range N, 2⁻¹ ^ i * g i + 2⁻¹ ^ N * f N := ih
      _ ≤ ∑ i ∈ Finset.range N, 2⁻¹ ^ i * g i +
          (2⁻¹ ^ N * g N + 2⁻¹ ^ (N + 1) * f (N + 1)) := by gcongr
      _ = ∑ i ∈ Finset.range (N + 1), 2⁻¹ ^ i * g i + 2⁻¹ ^ (N + 1) * f (N + 1) := by
        rw [Finset.sum_range_succ, add_assoc]

theorem overlapRatio_pos (e : ℝ) : 0 < overlapRatio e :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem overlapRatio_lt_one {e : ℝ} (e0 : 0 < e) : overlapRatio e < 1 := by
  unfold overlapRatio
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have : 0 < 1 / (2 * e) := by positivity
    linarith only [this])

/-- `μ^{-e} = √2`. -/
theorem overlapRatio_rpow_neg {e : ℝ} (e0 : 0 < e) :
    overlapRatio e ^ (-e) = Real.sqrt 2 := by
  unfold overlapRatio
  rw [← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
  congr 1
  field_simp

theorem overlapRadius_zero (μ : ℝ) : overlapRadius μ 0 = 9 / 5 := by
  unfold overlapRadius; norm_num

theorem overlapRadius_ge {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) (i : ℕ) :
    9 / 5 ≤ overlapRadius μ i ∧ overlapRadius μ i ≤ 2 := by
  unfold overlapRadius
  have := pow_pos h0 i
  have := pow_le_one₀ h0.le h1.le (n := i)
  constructor <;> linarith only [this, ‹0 < μ ^ i›]

theorem overlapRadius_gap (μ : ℝ) (i : ℕ) :
    overlapRadius μ (i + 1) - overlapRadius μ i = 1 / 5 * (1 - μ) * μ ^ i := by
  unfold overlapRadius
  rw [pow_succ]
  ring

theorem overlapRadius_lt {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) (i : ℕ) :
    overlapRadius μ i < overlapRadius μ (i + 1) := by
  have := overlapRadius_gap μ i
  have : 0 < 1 / 5 * (1 - μ) * μ ^ i := by
    have := pow_pos h0 i
    have : 0 < 1 - μ := by linarith only [h1]
    positivity
  linarith only [‹overlapRadius μ (i + 1) - overlapRadius μ i = _›, this]

/-- The step size to the power `-e`: `γ_i^{-e} = (0.2(1-μ))^{-e} (√2)^i`. -/
theorem overlapRadius_gap_rpow {e : ℝ} (e0 : 0 < e) (i : ℕ) :
    (overlapRadius (overlapRatio e) (i + 1) - overlapRadius (overlapRatio e) i) ^ (-e) =
      (1 / 5 * (1 - overlapRatio e)) ^ (-e) * Real.sqrt 2 ^ i := by
  have h0 := overlapRatio_pos e
  have h1 := overlapRatio_lt_one e0
  rw [overlapRadius_gap, Real.mul_rpow (by
    have : 0 < 1 - overlapRatio e := by linarith only [h1]
    positivity) (pow_pos h0 i).le, ← Real.rpow_natCast, ← Real.rpow_mul h0.le,
    mul_comm (i : ℝ), Real.rpow_mul h0.le, overlapRatio_rpow_neg e0, Real.rpow_natCast]

/-- The geometric sum `∑_{i<N} (1/2)^i (√2)^i ≤ 4`. -/
theorem overlap_geometric_le (N : ℕ) :
    ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i * Real.sqrt 2 ^ i ≤ 4 := by
  have hs : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hr : (1 / 2 : ℝ) * Real.sqrt 2 ≤ 3 / 4 := by linarith only [hs]
  have hr0 : (0 : ℝ) ≤ 1 / 2 * Real.sqrt 2 := by positivity
  have e1 : ∀ i : ℕ, (1 / 2 : ℝ) ^ i * Real.sqrt 2 ^ i = (1 / 2 * Real.sqrt 2) ^ i :=
    fun i => (mul_pow _ _ _).symm
  simp only [e1]
  rw [geom_sum_eq (by linarith only [hr]), div_le_iff_of_neg (by linarith only [hr])]
  have := pow_nonneg hr0 N
  linarith only [this, hr]

/-- Every step `i < N`, `N = ⌈2 log₂ (1+l)⌉`, has size at least `(1/5)(1 - μ)(1+l)^{-1/e}`
(Section 11: `γ S/2 ≥ c S (1+l)^{-q/d}`, `e = d/q`). -/
theorem overlap_gap_ge {e : ℝ} (e0 : 0 < e) {l : ℝ} (hl : 0 ≤ l) {i : ℕ}
    (hi : i < ⌈2 * Real.logb 2 (1 + l)⌉₊) :
    1 / 5 * (1 - overlapRatio e) * (1 + l) ^ (-(1 / e)) ≤
      overlapRadius (overlapRatio e) (i + 1) - overlapRadius (overlapRatio e) i := by
  set μ := overlapRatio e with hμ
  have h0 : 0 < μ := overlapRatio_pos e
  have h1 : μ < 1 := overlapRatio_lt_one e0
  set N := ⌈2 * Real.logb 2 (1 + l)⌉₊ with hN
  rw [overlapRadius_gap]
  have hpos : 0 < 1 / 5 * (1 - μ) := by
    have : 0 < 1 - μ := by linarith only [h1]
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  -- `(1+l)^{-1/e} ≤ μ^{N-1} ≤ μ^i`
  have hl1 : 0 < 1 + l := by linarith only [hl]
  have hNm : (N : ℝ) - 1 ≤ 2 * Real.logb 2 (1 + l) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.logb 2 (1 + l) by
      have : 0 ≤ Real.logb 2 (1 + l) := Real.logb_nonneg (by norm_num) (by linarith only [hl])
      positivity)
    linarith only [this]
  have hi' : μ ^ (N - 1) ≤ μ ^ i := pow_le_pow_of_le_one h0.le h1.le (by omega)
  refine le_trans ?_ hi'
  have hrewrite : μ ^ (N - 1) = (2 : ℝ) ^ (-(1 / (2 * e)) * ((N - 1 : ℕ) : ℝ)) := by
    rw [hμ]; unfold overlapRatio
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (1 + l) := by
    have : N ≥ 1 := by omega
    rw [Nat.cast_sub this]; push_cast; exact hNm
  have : (1 + l) ^ (-(1 / e)) = (2 : ℝ) ^ (-(1 / (2 * e)) * (2 * Real.logb 2 (1 + l))) := by
    have : (1 + l) = (2 : ℝ) ^ (Real.logb 2 (1 + l)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hl1).symm
    conv_lhs => rw [this]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  rw [this, hrewrite]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have : 0 < 1 / (2 * e) := by positivity
  nlinarith only [hN1, this]

/-- **The iteration** (Section 11).  `F ρ` is a supremum over `V_ρ` (any family
monotone on `[1.8, 2]`); the one-step estimate is the printed
`sup_{V_ϱ}|u| ≤ ½ sup_{V_ϱ'}|u| + C γ^{-e} X` with `e = d/q`.  The constant of the conclusion
is `overlapIterConst e · C₀`, independent of `N`. -/
theorem overlap_iteration {e : ℝ} (e0 : 0 < e) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (X : ℝ≥0∞)
    {g₀ : ℝ} (F : ℝ → ℝ≥0∞) (hmono : ∀ ρ ρ' : ℝ, 9 / 5 ≤ ρ → ρ ≤ ρ' → ρ' ≤ 2 → F ρ ≤ F ρ')
    (hstep : ∀ ρ ρ' : ℝ, 9 / 5 ≤ ρ → ρ < ρ' → ρ' ≤ 2 → g₀ ≤ ρ' - ρ →
      F ρ ≤ 2⁻¹ * F ρ' + ENNReal.ofReal (C₀ * (ρ' - ρ) ^ (-e)) * X) (N : ℕ)
    (hN : ∀ i < N, g₀ ≤ overlapRadius (overlapRatio e) (i + 1) - overlapRadius (overlapRatio e) i) :
    F (9 / 5) ≤ ENNReal.ofReal (overlapIterConst e * C₀) * X + 2⁻¹ ^ N * F 2 := by
  set μ := overlapRatio e with hμ
  have h0 : 0 < μ := overlapRatio_pos e
  have h1 : μ < 1 := overlapRatio_lt_one e0
  set c1 : ℝ := (1 / 5 * (1 - μ)) ^ (-e) with hc1
  have hc1p : 0 ≤ c1 := Real.rpow_nonneg (by
    have : 0 < 1 - μ := by linarith only [h1]
    positivity) _
  set g : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (C₀ * c1 * Real.sqrt 2 ^ i) * X with hg
  have hstep' : ∀ i < N, F (overlapRadius μ i) ≤ 2⁻¹ * F (overlapRadius μ (i + 1)) + g i := by
    intro i hi
    have := hstep (overlapRadius μ i) (overlapRadius μ (i + 1)) (overlapRadius_ge h0 h1 i).1
      (overlapRadius_lt h0 h1 i) (overlapRadius_ge h0 h1 (i + 1)).2 (hN i hi)
    rw [overlapRadius_gap_rpow e0, ← mul_assoc] at this
    exact this
  have hu := overlap_unroll (fun i => F (overlapRadius μ i)) g N hstep'
  simp only [overlapRadius_zero] at hu
  refine hu.trans (add_le_add ?_ ?_)
  · have hhalf : ∀ i : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ i) = (2⁻¹ : ℝ≥0∞) ^ i := by
      intro i
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    have e1 : ∀ i : ℕ, (2⁻¹ : ℝ≥0∞) ^ i * g i =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ i * (C₀ * c1 * Real.sqrt 2 ^ i)) * X := by
      intro i
      rw [ENNReal.ofReal_mul (by positivity), hhalf, hg, mul_assoc]
    simp only [e1]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    gcongr
    have : ∀ i : ℕ, (1 / 2 : ℝ) ^ i * (C₀ * c1 * Real.sqrt 2 ^ i) =
        C₀ * c1 * ((1 / 2 : ℝ) ^ i * Real.sqrt 2 ^ i) := fun i => by ring
    simp only [this, ← Finset.mul_sum]
    unfold overlapIterConst
    rw [← hμ, ← hc1]
    have hg := overlap_geometric_le N
    have : 0 ≤ C₀ * c1 := mul_nonneg hC₀ hc1p
    nlinarith only [mul_le_mul_of_nonneg_left hg this]
  · gcongr
    exact hmono _ _ (overlapRadius_ge h0 h1 N).1 (overlapRadius_ge h0 h1 N).2 le_rfl

/-- `2^{-N} ≤ (1+l)^{-2}` for `N = ⌈2 log₂ (1+l)⌉` (Section 11). -/
theorem overlap_pow_half_le {l : ℝ} (hl : 0 ≤ l) :
    (2⁻¹ : ℝ≥0∞) ^ ⌈2 * Real.logb 2 (1 + l)⌉₊ ≤ ENNReal.ofReal (1 / (1 + l) ^ 2) := by
  set N := ⌈2 * Real.logb 2 (1 + l)⌉₊ with hN
  have h1 : 0 < 1 + l := by linarith only [hl]
  have hle : 2 * Real.logb 2 (1 + l) ≤ (N : ℝ) := Nat.le_ceil _
  have h2 : (1 + l) ^ 2 ≤ (2 : ℝ) ^ N := by
    calc (1 + l) ^ 2 = ((2 : ℝ) ^ (Real.logb 2 (1 + l))) ^ 2 := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) h1]
      _ = (2 : ℝ) ^ (2 * Real.logb 2 (1 + l)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
      _ ≤ (2 : ℝ) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = (2 : ℝ) ^ N := Real.rpow_natCast _ _
  have h3 : (1 : ℝ) / (2 : ℝ) ^ N ≤ 1 / (1 + l) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) h2
  have h4 : (2⁻¹ : ℝ≥0∞) ^ N = ENNReal.ofReal (1 / (2 : ℝ) ^ N) := by
    rw [one_div, ← inv_pow, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  rw [h4]
  exact ENNReal.ofReal_le_ofReal h3

end IsotropicDrift.UpdateOverlap

end
