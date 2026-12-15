/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IsotropicDrift.Foundations.HarnackTools.MoserLimit
import IsotropicDrift.Foundations.HarnackTools.MoserSums

/-! # Moser's iteration as an abstract lemma (Section 9)

A family of reverse Hölder inequalities on nested measurable sets `V σ` with a measure `μ`, for the
exponents `q₀ κ^j`, gives an essential-supremum bound.
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X]

private theorem step_norm {N N' : ℝ≥0∞} {κ q₀ D : ℝ} (hκ : 0 < κ) (hq₀ : 0 < q₀) (j : ℕ)
    (hD : 0 ≤ D) (h : N' ^ (1 / κ) ≤ ENNReal.ofReal D * N) :
    N' ^ (1 / (q₀ * κ ^ (j + 1))) ≤
      ENNReal.ofReal (D ^ (1 / (q₀ * κ ^ j))) * N ^ (1 / (q₀ * κ ^ j)) := by
  have hexp : 1 / (q₀ * κ ^ (j + 1)) = 1 / κ * (1 / (q₀ * κ ^ j)) := by
    field_simp
    ring
  have he0 : 0 ≤ 1 / (q₀ * κ ^ j) := by positivity
  rw [hexp, ENNReal.rpow_mul, ← ENNReal.ofReal_rpow_of_nonneg hD he0,
    ← ENNReal.mul_rpow_of_nonneg _ _ he0]
  exact ENNReal.rpow_le_rpow h he0

/-- **Moser's iteration.** If for all `j` and `σ < σ'` in `[σ₀, σ₁]`
`(∫_{V σ} f^{q₀κ^{j+1}})^{1/κ} ≤ K^{1+j} (σ'-σ)^{-θ} ∫_{V σ'} f^{q₀κ^j}`, then for
`σ₀ ≤ σ < σ' ≤ σ₁` with `σ' - σ ≤ 1`,
`ess sup_{V σ} f ≤ [C (σ'-σ)^{-ν}]^{1/q₀} ‖f‖_{L^{q₀}(V σ')}`, `C = (2^θ K)^{κ²/(κ-1)²}`,
`ν = θκ/(κ-1)`. -/
theorem moser_iteration (μ : Measure X) (V : ℝ → Set X)
    {σ₀ σ₁ κ θ K q₀ : ℝ} (hκ : 1 < κ) (hθ : 0 < θ) (hK : 1 ≤ K) (hq₀ : 0 < q₀)
    (hmono : ∀ σ σ', σ₀ ≤ σ → σ ≤ σ' → σ' ≤ σ₁ → V σ ⊆ V σ')
    {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hrev : ∀ (j : ℕ) (σ σ' : ℝ), σ₀ ≤ σ → σ < σ' → σ' ≤ σ₁ →
      (∫⁻ x in V σ, ENNReal.ofReal (f x) ^ (q₀ * κ ^ (j + 1)) ∂μ) ^ (1 / κ) ≤
        ENNReal.ofReal (K ^ (1 + j) * (σ' - σ) ^ (-θ)) *
          ∫⁻ x in V σ', ENNReal.ofReal (f x) ^ (q₀ * κ ^ j) ∂μ)
    {σ σ' : ℝ} (h0 : σ₀ ≤ σ) (h1 : σ < σ') (h2 : σ' ≤ σ₁) (h3 : σ' - σ ≤ 1) :
    ∀ᵐ x ∂μ, x ∈ V σ → ENNReal.ofReal (f x) ≤
      ENNReal.ofReal (((2 ^ θ * K) ^ (κ ^ 2 / (κ - 1) ^ 2) *
        (σ' - σ) ^ (-(θ * κ / (κ - 1)))) ^ (1 / q₀)) *
      eLpNorm f (ENNReal.ofReal q₀) (μ.restrict (V σ')) := by
  set d := σ' - σ with hd
  have hd0 : 0 < d := sub_pos.mpr h1
  have hκ0 : 0 < κ := by linarith
  set r := κ⁻¹ with hr
  have hr0 : 0 ≤ r := inv_nonneg.mpr hκ0.le
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hκ
  set Xc : ℝ := 2 ^ θ * K with hXc
  set Yc : ℝ := d ^ (-θ) with hYc
  have hX1 : 1 ≤ Xc := by
    have : 1 ≤ (2 : ℝ) ^ θ := Real.one_le_rpow (by norm_num) hθ.le
    nlinarith
  have hY1 : 1 ≤ Yc := by
    rw [hYc, Real.rpow_neg hd0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hd0 _)).mpr (Real.rpow_le_one hd0.le h3 hθ.le)
  have hX0 : 0 < Xc := by linarith
  have hY0 : 0 < Yc := by linarith
  let a : ℕ → ℝ := fun j => σ + (1 / 2) ^ j * d
  let N : ℕ → ℝ≥0∞ := fun j => ∫⁻ x in V (a j), ENNReal.ofReal (f x) ^ (q₀ * κ ^ j) ∂μ
  let E : ℕ → ℝ≥0∞ := fun j => N j ^ (1 / (q₀ * κ ^ j))
  let S1 : ℕ → ℝ := fun j => ∑ i ∈ range j, r ^ i
  let S2 : ℕ → ℝ := fun j => ∑ i ∈ range j, ((1 : ℝ) + i) * r ^ i
  have hhalf : ∀ j : ℕ, 0 < (1 / 2 : ℝ) ^ j := fun j => by positivity
  have ha_ge : ∀ j, σ ≤ a j := fun j => by simp only [a]; nlinarith [hhalf j]
  have ha_le : ∀ j, a j ≤ σ' := fun j => by
    simp only [a]
    have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hstep : ∀ j : ℕ, (N (j + 1)) ^ (1 / κ) ≤ ENNReal.ofReal (Xc ^ (1 + j) * Yc) * N j := by
    intro j
    have hlt : a (j + 1) < a j := by
      simp only [a, pow_succ]; nlinarith [hhalf j]
    have hdiff : a j - a (j + 1) = (1 / 2) ^ (j + 1) * d := by
      simp only [a, pow_succ]; ring
    have := hrev j (a (j + 1)) (a j) (h0.trans (ha_ge _)) hlt (ha_le j |>.trans h2)
    rw [hdiff] at this
    have hcoef : K ^ (1 + j) * ((1 / 2) ^ (j + 1) * d) ^ (-θ) = Xc ^ (1 + j) * Yc := by
      rw [Real.mul_rpow (by positivity) hd0.le, hXc, mul_pow, hYc]
      have : ((1 / 2 : ℝ) ^ (j + 1)) ^ (-θ) = (2 ^ θ) ^ (j + 1) := by
        rw [one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
          show -(((j + 1 : ℕ) : ℝ) * -θ) = θ * ((j + 1 : ℕ) : ℝ) by ring,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [this]; ring
    rw [hcoef] at this
    exact this
  have hexp : ∀ j : ℕ, 1 / (q₀ * κ ^ j) = r ^ j / q₀ := fun j => by
    rw [hr, inv_pow]; field_simp
  have hDe : ∀ j : ℕ, (Xc ^ (1 + j) * Yc) ^ (1 / (q₀ * κ ^ j)) =
      Xc ^ (((1 + j) * r ^ j) / q₀) * Yc ^ (r ^ j / q₀) := by
    intro j
    rw [Real.mul_rpow (by positivity) hY0.le, hexp, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    congr 2
    push_cast
    ring
  have hE : ∀ j : ℕ, E j ≤ ENNReal.ofReal (Xc ^ (S2 j / q₀) * Yc ^ (S1 j / q₀)) * E 0 := by
    intro j
    induction j with
    | zero => simp [S1, S2]
    | succ j ih =>
      have hs := step_norm hκ0 hq₀ j (by positivity : 0 ≤ Xc ^ (1 + j) * Yc) (hstep j)
      have hs' : E (j + 1) ≤ ENNReal.ofReal ((Xc ^ (1 + j) * Yc) ^ (1 / (q₀ * κ ^ j))) * E j := hs
      refine hs'.trans ?_
      calc ENNReal.ofReal ((Xc ^ (1 + j) * Yc) ^ (1 / (q₀ * κ ^ j))) * E j
          ≤ ENNReal.ofReal ((Xc ^ (1 + j) * Yc) ^ (1 / (q₀ * κ ^ j))) *
            (ENNReal.ofReal (Xc ^ (S2 j / q₀) * Yc ^ (S1 j / q₀)) * E 0) := by gcongr
        _ = ENNReal.ofReal (Xc ^ (S2 (j + 1) / q₀) * Yc ^ (S1 (j + 1) / q₀)) * E 0 := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hDe]
          congr 2
          simp only [S1, S2, sum_range_succ]
          rw [show (∑ i ∈ range j, ((1 : ℝ) + i) * r ^ i + (1 + j) * r ^ j) / q₀ =
              (∑ i ∈ range j, ((1 : ℝ) + i) * r ^ i) / q₀ + ((1 + j) * r ^ j) / q₀ by ring,
            show (∑ i ∈ range j, r ^ i + r ^ j) / q₀ = (∑ i ∈ range j, r ^ i) / q₀ + r ^ j / q₀
              by ring, Real.rpow_add hX0, Real.rpow_add hY0]
          ring
  have hS1 : ∀ j, S1 j ≤ (1 - r)⁻¹ := fun j => sum_geom_le hr0 hr1 j
  have hS2 : ∀ j, S2 j ≤ ((1 - r)⁻¹) ^ 2 := fun j => sum_arith_geom_le hr0 hr1 j
  have hk1 : (1 - r)⁻¹ = κ / (κ - 1) := by
    have : κ - 1 ≠ 0 := by linarith
    rw [hr]; field_simp
  set Lr : ℝ := Xc ^ (((1 - r)⁻¹) ^ 2 / q₀) * Yc ^ ((1 - r)⁻¹ / q₀) with hLr
  have hLr_ge : ∀ j, Xc ^ (S2 j / q₀) * Yc ^ (S1 j / q₀) ≤ Lr := fun j => by
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact Real.rpow_le_rpow_of_exponent_le hX1 (div_le_div_of_nonneg_right (hS2 j) hq₀.le)
    · exact Real.rpow_le_rpow_of_exponent_le hY1 (div_le_div_of_nonneg_right (hS1 j) hq₀.le)
  have hnorm : eLpNorm f (ENNReal.ofReal q₀) (μ.restrict (V σ')) = E 0 := by
    have hαt : (ENNReal.ofReal q₀).toReal = q₀ := ENNReal.toReal_ofReal hq₀.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq₀) (by simp)
      hf.aestronglyMeasurable, hαt]
    have ha0 : a 0 = σ' := by simp only [a]; rw [pow_zero, one_mul, hd]; ring
    simp only [E, N, ha0, pow_zero, mul_one]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal (hf0 x)]
  have hreal : Lr = ((Xc ^ (κ ^ 2 / (κ - 1) ^ 2)) * d ^ (-(θ * κ / (κ - 1)))) ^ (1 / q₀) := by
    rw [Real.mul_rpow (by positivity) (by positivity), hLr, ← Real.rpow_mul hX0.le, hk1,
      hYc, ← Real.rpow_mul hd0.le, ← Real.rpow_mul (by positivity), div_pow]
    rw [show κ ^ 2 / (κ - 1) ^ 2 * (1 / q₀) = κ ^ 2 / (κ - 1) ^ 2 / q₀ by ring,
      show -(θ * κ / (κ - 1)) * (1 / q₀) = -θ * (κ / (κ - 1) / q₀) by ring]
  rw [← hreal, hnorm]
  by_cases hE0 : E 0 = ⊤
  · refine Filter.Eventually.of_forall fun x _ => ?_
    rw [hE0, ENNReal.mul_top (by simp; positivity)]
    exact le_top
  have hLtop : ENNReal.ofReal Lr * E 0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE0
  have hq : Tendsto (fun j : ℕ => q₀ * κ ^ j) atTop atTop :=
    Tendsto.const_mul_atTop hq₀ (tendsto_pow_atTop_atTop_of_one_lt hκ)
  have hbound : ∀ j : ℕ, ∫⁻ x, ENNReal.ofReal (f x) ^ (q₀ * κ ^ j) ∂(μ.restrict (V σ)) ≤
      (ENNReal.ofReal Lr * E 0) ^ (q₀ * κ ^ j) := by
    intro j
    have hqj : 0 < q₀ * κ ^ j := by positivity
    calc ∫⁻ x, ENNReal.ofReal (f x) ^ (q₀ * κ ^ j) ∂(μ.restrict (V σ)) ≤ N j :=
          lintegral_mono_set (hmono _ _ h0 (ha_ge j) (ha_le j |>.trans h2))
      _ = (E j) ^ (q₀ * κ ^ j) := by
          simp only [E]; rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hqj.ne', ENNReal.rpow_one]
      _ ≤ _ := by
          gcongr
          exact (hE j).trans (by gcongr; exact hLr_ge j)
  have hae := ae_le_of_lintegral_rpow_le (μ.restrict (V σ)) (g := fun x => ENNReal.ofReal (f x))
    hf.ennreal_ofReal.aemeasurable hLtop hq hbound
  exact ae_imp_of_ae_restrict hae
