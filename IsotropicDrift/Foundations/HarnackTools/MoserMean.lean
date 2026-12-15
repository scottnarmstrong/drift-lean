/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IsotropicDrift.Foundations.HarnackTools.MoserIteration
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Moser's iteration: the sup bound in mean form (Section 9, `e.harnack.sup`)

From the iteration with exponents `α' κ^j`, `α/2 ≤ α' ≤ α ≤ 1`, and `μ(V σ') ≤ M`:
`ess sup_{V σ} f ≤ [C' (σ'-σ)^{-2ν}]^{1/α} (⨍_{V σ'} f^α dμ)^{1/α}`, `C' = max{1, CM}²`.
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- **Moser's iteration, mean form** (`e.harnack.sup`). The iteration hypothesis is for the
exponents `α' κ^j`; the conclusion is for the mean of `f^α`, `α' ≤ α ≤ 2α'`, `α ≤ 1`, with
`C = (2^θ K)^{κ²/(κ-1)²}`, `ν = θκ/(κ-1)`. -/
theorem moser_sup_mean (μ : Measure X) (V : ℝ → Set X)
    {σ₀ σ₁ κ θ K α α' M : ℝ} (hκ : 1 < κ) (hθ : 0 < θ) (hK : 1 ≤ K) (hα' : 0 < α')
    (hα'α : α' ≤ α) (hαα' : α ≤ 2 * α')
    (hmono : ∀ σ σ', σ₀ ≤ σ → σ ≤ σ' → σ' ≤ σ₁ → V σ ⊆ V σ')
    {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hrev : ∀ (j : ℕ) (σ σ' : ℝ), σ₀ ≤ σ → σ < σ' → σ' ≤ σ₁ →
      (∫⁻ x in V σ, ENNReal.ofReal (f x) ^ (α' * κ ^ (j + 1)) ∂μ) ^ (1 / κ) ≤
        ENNReal.ofReal (K ^ (1 + j) * (σ' - σ) ^ (-θ)) *
          ∫⁻ x in V σ', ENNReal.ofReal (f x) ^ (α' * κ ^ j) ∂μ)
    {σ σ' : ℝ} (h0 : σ₀ ≤ σ) (h1 : σ < σ') (h2 : σ' ≤ σ₁) (h3 : σ' - σ ≤ 1)
    (hfin : μ (V σ') ≠ ⊤) (hM : μ.real (V σ') ≤ M)
    (hint : IntegrableOn (fun x => f x ^ α) (V σ') μ) :
    ∀ᵐ x ∂μ, x ∈ V σ → f x ≤
      ((max 1 ((2 ^ θ * K) ^ (κ ^ 2 / (κ - 1) ^ 2) * M)) ^ 2 *
        (σ' - σ) ^ (-(2 * (θ * κ / (κ - 1))))) ^ (1 / α) *
        (⨍ y in V σ', f y ^ α ∂μ) ^ (1 / α) := by
  have hmain := moser_iteration μ V hκ hθ hK hα' hmono hf hf0 hrev h0 h1 h2 h3
  have hα0 : 0 < α := hα'.trans_le hα'α
  set d := σ' - σ with hd
  have hd0 : 0 < d := sub_pos.mpr h1
  set C := (2 ^ θ * K) ^ (κ ^ 2 / (κ - 1) ^ 2) with hC
  have hC0 : 0 < C := by positivity
  set ν := θ * κ / (κ - 1) with hν
  have hν0 : 0 < ν := div_pos (mul_pos hθ (by linarith)) (by linarith)
  set Q := C * d ^ (-ν) with hQ
  -- Hölder
  have hholder : eLpNorm f (ENNReal.ofReal α') (μ.restrict (V σ')) ≤
      eLpNorm f (ENNReal.ofReal α) (μ.restrict (V σ')) *
        (μ (V σ')) ^ (1 / α' - 1 / α) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict (V σ'))
      (ENNReal.ofReal_le_ofReal hα'α) hf.aestronglyMeasurable
    rwa [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hα'.le,
      ENNReal.toReal_ofReal hα0.le] at this
  set I := ∫ y in V σ', f y ^ α ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (hf0 x) _
  set m := μ.real (V σ') with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hmean0 : 0 ≤ ⨍ y in V σ', f y ^ α ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hm0) hI0
  have hIm : I = m * ⨍ y in V σ', f y ^ α ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    by_cases hm' : m = 0
    · have : μ (V σ') = 0 := by
        rw [hm, measureReal_def] at hm'
        exact (ENNReal.toReal_eq_zero_iff _).mp hm' |>.resolve_right hfin
      rw [hI, setIntegral_measure_zero _ this, hm']; simp
    · rw [← mul_assoc, mul_inv_cancel₀ hm', one_mul]
  have hnormα : eLpNorm f (ENNReal.ofReal α) (μ.restrict (V σ')) =
      ENNReal.ofReal (I ^ (1 / α)) := by
    have hαt : (ENNReal.ofReal α).toReal = α := ENNReal.toReal_ofReal hα0.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hα0) (by simp)
      hf.aestronglyMeasurable, hαt, ← ENNReal.ofReal_rpow_of_nonneg hI0 (by positivity)]
    congr 1
    rw [hI, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hf0 x) _)]
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal (hf0 x), ENNReal.ofReal_rpow_of_nonneg (hf0 x) hα0.le]
  have hexp0 : 0 ≤ 1 / α' - 1 / α := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hα' hα'α
  have hμ : μ (V σ') ^ (1 / α' - 1 / α) = ENNReal.ofReal (m ^ (1 / α' - 1 / α)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hm0 hexp0, hm, measureReal_def,
      ENNReal.ofReal_toReal hfin]
  -- the real bound
  have hZ1 : 1 ≤ d ^ (-ν) := by
    rw [Real.rpow_neg hd0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hd0 _)).mpr (Real.rpow_le_one hd0.le h3 hν0.le)
  set Z := max 1 (C * M) * d ^ (-ν) with hZ
  have hZ1' : 1 ≤ Z := by
    rw [hZ]; nlinarith [le_max_left 1 (C * M)]
  have hQm : Q * m ≤ Z := by
    rw [hQ, hZ]
    have : C * m ≤ max 1 (C * M) := (mul_le_mul_of_nonneg_left hM hC0.le).trans (le_max_right _ _)
    nlinarith [Real.rpow_nonneg hd0.le (-ν)]
  have hQ0 : 0 ≤ Q := by positivity
  have hZ2 : (Q * m) ^ (1 / α') ≤ (Z ^ 2) ^ (1 / α) := by
    calc (Q * m) ^ (1 / α') ≤ Z ^ (1 / α') := Real.rpow_le_rpow (by positivity) hQm (by positivity)
      _ ≤ Z ^ (2 / α) := Real.rpow_le_rpow_of_exponent_le hZ1' (by
          rw [div_le_div_iff₀ hα' hα0]; linarith)
      _ = (Z ^ 2) ^ (1 / α) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
  have hZsq : Z ^ 2 = (max 1 (C * M)) ^ 2 * d ^ (-(2 * ν)) := by
    rw [hZ, mul_pow, ← Real.rpow_natCast (d ^ (-ν)) 2, ← Real.rpow_mul hd0.le]
    congr 2; push_cast; ring
  filter_upwards [hmain] with x hx hxV
  have hx' := hx hxV
  rw [hnormα] at hholder
  have hreal : Q ^ (1 / α') * (I ^ (1 / α) * m ^ (1 / α' - 1 / α)) =
      (Q * m) ^ (1 / α') * (⨍ y in V σ', f y ^ α ∂μ) ^ (1 / α) := by
    rw [hIm, Real.mul_rpow hm0 hmean0, Real.mul_rpow hQ0 hm0]
    have hpos : 1 / α + (1 / α' - 1 / α) ≠ 0 := by
      have : 0 < 1 / α' := by positivity
      intro h; linarith
    have : m ^ (1 / α) * m ^ (1 / α' - 1 / α) = m ^ (1 / α') := by
      rw [← Real.rpow_add' hm0 hpos]
      congr 1; ring
    calc _ = Q ^ (1 / α') * ((m ^ (1 / α) * m ^ (1 / α' - 1 / α)) *
          (⨍ y in V σ', f y ^ α ∂μ) ^ (1 / α)) := by ring
      _ = _ := by rw [this]; ring
  have hmain' : ENNReal.ofReal (f x) ≤ ENNReal.ofReal ((Q * m) ^ (1 / α') *
      (⨍ y in V σ', f y ^ α ∂μ) ^ (1 / α)) := by
    rw [← hreal]
    refine hx'.trans ?_
    calc ENNReal.ofReal (Q ^ (1 / α')) * eLpNorm f (ENNReal.ofReal α') (μ.restrict (V σ'))
        ≤ ENNReal.ofReal (Q ^ (1 / α')) * (ENNReal.ofReal (I ^ (1 / α)) *
          ENNReal.ofReal (m ^ (1 / α' - 1 / α))) := by
          rw [← hμ]; gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain'
  refine this.trans ?_
  rw [hZsq] at hZ2
  exact mul_le_mul_of_nonneg_right hZ2 (Real.rpow_nonneg hmean0 _)
