/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IsotropicDrift.Foundations.HarnackTools.MoserMean

/-! # Moser's iteration for powers of a positive function (Section 9)

The paper's form: `h > 0`, exponents `t_j = s α' κ^j` with `s = ± 1/Θ` (`f = h^s`, so `h^{t_j} =
f^{α'κ^j}`), reverse Hölder inequalities `e.harnack.rec` of the shape
`(∫_{V σ} h^{κ t_j})^{1/κ} ≤ K^{1+j}(σ'-σ)^{-θ} ∫_{V σ'} h^{t_j}`. The sign of `s` selects the sup
bound for `h^{1/Θ}` or for `h^{-1/Θ}` (an inf bound for `h`).
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- **`e.harnack.sup`** from **`e.harnack.rec`**: Moser's iteration for `f = h^s`. -/
theorem moser_sup_pow (μ : Measure X) (V : ℝ → Set X)
    {σ₀ σ₁ κ θ K α α' M s : ℝ} (hκ : 1 < κ) (hθ : 0 < θ) (hK : 1 ≤ K) (hα' : 0 < α')
    (hα'α : α' ≤ α) (hαα' : α ≤ 2 * α')
    (hmono : ∀ σ σ', σ₀ ≤ σ → σ ≤ σ' → σ' ≤ σ₁ → V σ ⊆ V σ')
    {h : X → ℝ} (hh : Measurable h) (hh0 : ∀ x, 0 < h x)
    (hrec : ∀ (j : ℕ) (σ σ' : ℝ), σ₀ ≤ σ → σ < σ' → σ' ≤ σ₁ →
      (∫⁻ x in V σ, ENNReal.ofReal (h x ^ (κ * (s * α' * κ ^ j))) ∂μ) ^ (1 / κ) ≤
        ENNReal.ofReal (K ^ (1 + j) * (σ' - σ) ^ (-θ)) *
          ∫⁻ x in V σ', ENNReal.ofReal (h x ^ (s * α' * κ ^ j)) ∂μ)
    {σ σ' : ℝ} (h0 : σ₀ ≤ σ) (h1 : σ < σ') (h2 : σ' ≤ σ₁) (h3 : σ' - σ ≤ 1)
    (hfin : μ (V σ') ≠ ⊤) (hM : μ.real (V σ') ≤ M)
    (hint : IntegrableOn (fun x => h x ^ (s * α)) (V σ') μ) :
    ∀ᵐ x ∂μ, x ∈ V σ → h x ^ s ≤
      ((max 1 ((2 ^ θ * K) ^ (κ ^ 2 / (κ - 1) ^ 2) * M)) ^ 2 *
        (σ' - σ) ^ (-(2 * (θ * κ / (κ - 1))))) ^ (1 / α) *
        (⨍ y in V σ', h y ^ (s * α) ∂μ) ^ (1 / α) := by
  have hpow : ∀ (x : X) (q : ℝ), (h x ^ s) ^ q = h x ^ (s * q) := fun x q =>
    (Real.rpow_mul (hh0 x).le s q).symm
  refine moser_sup_mean μ V hκ hθ hK hα' hα'α hαα' hmono (f := fun x => h x ^ s)
    (hh.pow_const s) (fun x => Real.rpow_nonneg (hh0 x).le s) ?_ h0 h1 h2 h3 hfin hM ?_ |>.mono
    fun x hx hxV => ?_
  · intro j σ σ' a b c
    have := hrec j σ σ' a b c
    have e1 : ∀ q : ℝ, 0 ≤ q → ∀ x : X, ENNReal.ofReal (h x ^ s) ^ q =
        ENNReal.ofReal (h x ^ (s * q)) := fun q hq x => by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hh0 x).le s) hq, hpow]
    have hk : 0 ≤ κ ^ j := by positivity
    have A : ∫⁻ x in V σ, ENNReal.ofReal (h x ^ s) ^ (α' * κ ^ (j + 1)) ∂μ =
        ∫⁻ x in V σ, ENNReal.ofReal (h x ^ (κ * (s * α' * κ ^ j))) ∂μ :=
      lintegral_congr fun x => by
        rw [e1 _ (by positivity), show s * (α' * κ ^ (j + 1)) = κ * (s * α' * κ ^ j) by ring]
    have B : ∫⁻ x in V σ', ENNReal.ofReal (h x ^ s) ^ (α' * κ ^ j) ∂μ =
        ∫⁻ x in V σ', ENNReal.ofReal (h x ^ (s * α' * κ ^ j)) ∂μ :=
      lintegral_congr fun x => by
        rw [e1 _ (by positivity), show s * (α' * κ ^ j) = s * α' * κ ^ j by ring]
    rw [A, B]; exact this
  · simpa only [hpow] using hint
  · simpa only [hpow] using hx hxV

end IsotropicDrift.Foundations.HarnackTools
