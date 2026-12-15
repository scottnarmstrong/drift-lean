/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import IsotropicDrift.Foundations.Gamma.Moments
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Graph node `l.drift#tail-moment`

Section 6: if `0 ≤ Y ≤ O_{Γ₁}(A)` then `E[Y^p]^{1/p} ≤ 2pA` for `p ≥ 1`; conversely, if
`E[Y^p]^{1/p} ≤ pA` for every `p ≥ 2d`, then `Y ≤ O_{Γ₁}(2edA)`.

The first statement is `Foundations.lintegral_rpow_le_of_tail` (any `A ≥ 0`).  The converse is
`Foundations.tail_of_lintegral_rpow_le` for `A > 0`; here it is stated for every `A ≥ 0`, as in
the paper: at `A = 0` the moments vanish and `Y = 0` almost surely.  `Y ≤ O_{Γ₁}(B)` is written
out as `P[Y > t B] ≤ e^{-t}` for `t ≥ 1`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.GraphNodes

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ≥0∞}

/-- The converse conversion at an arbitrary threshold `D ≥ 1` of the moment orders, for every
`A ≥ 0`: if `E[X^p]^{1/p} ≤ pA` for all `p ≥ D`, then `X ≤ O_{Γ₁}(e D A)`. -/
theorem graphNode_tail_of_moments (hX : AEMeasurable X P) {A : ℝ} (hA : 0 ≤ A) {D : ℝ}
    (hD : 1 ≤ D)
    (h : ∀ p : ℝ, D ≤ p → (∫⁻ ω, X ω ^ p ∂P) ^ p⁻¹ ≤ ENNReal.ofReal (p * A)) :
    ∀ t : ℝ, 1 ≤ t →
      P {ω | ENNReal.ofReal (t * (Real.exp 1 * D * A)) < X ω} ≤
        ENNReal.ofReal (Real.exp (-t)) := by
  rcases hA.eq_or_lt with hA0 | hApos
  swap
  · exact Foundations.tail_of_lintegral_rpow_le hX hApos hD h
  intro t _
  subst hA0
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have h1 := h D le_rfl
  rw [mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
    ENNReal.rpow_eq_zero_iff_of_pos (inv_pos.mpr hD0),
    lintegral_eq_zero_iff' (hX.pow_const D)] at h1
  have hae : ∀ᵐ ω ∂P, X ω = 0 :=
    h1.mono fun ω hω => (ENNReal.rpow_eq_zero_iff_of_pos hD0).mp hω
  have hz : P {ω | ENNReal.ofReal (t * (Real.exp 1 * D * 0)) < X ω} = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hae)
    change X ω ≠ 0
    exact fun h0 => absurd (h0 ▸ hω : ENNReal.ofReal (t * (Real.exp 1 * D * 0)) < 0) not_lt_zero
  rw [hz]
  exact zero_le

/-- **`l.drift#tail-moment`**, converse part (Section 6): if `A ≥ 0` and
`E[X^p]^{1/p} ≤ pA` for every `p ≥ 2d`, then `X ≤ O_{Γ₁}(2 e d A)`. -/
theorem graphNode_l_drift_tail_of_moments {d : ℕ} (hd : 1 ≤ d) (hX : AEMeasurable X P) {A : ℝ}
    (hA : 0 ≤ A)
    (h : ∀ p : ℝ, 2 * (d : ℝ) ≤ p → (∫⁻ ω, X ω ^ p ∂P) ^ p⁻¹ ≤ ENNReal.ofReal (p * A)) :
    ∀ t : ℝ, 1 ≤ t →
      P {ω | ENNReal.ofReal (t * (2 * Real.exp 1 * d * A)) < X ω} ≤
        ENNReal.ofReal (Real.exp (-t)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  intro t ht
  have h1 := graphNode_tail_of_moments hX hA (D := 2 * (d : ℝ)) (by linarith only [hd']) h t ht
  rwa [show Real.exp 1 * (2 * (d : ℝ)) * A = 2 * Real.exp 1 * d * A by ring] at h1

/-- **`l.drift#tail-moment`** (Section 6), both parts, for every `A ≥ 0`. -/
theorem graphNode_l_drift_tail_moment {d : ℕ} (hd : 1 ≤ d) (hX : AEMeasurable X P) {A : ℝ}
    (hA : 0 ≤ A) :
    ((∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * A) < X ω} ≤
          ENNReal.ofReal (Real.exp (-t))) →
        ∀ p : ℝ, 1 ≤ p → (∫⁻ ω, X ω ^ p ∂P) ^ p⁻¹ ≤ ENNReal.ofReal (2 * p * A)) ∧
      ((∀ p : ℝ, 2 * (d : ℝ) ≤ p → (∫⁻ ω, X ω ^ p ∂P) ^ p⁻¹ ≤ ENNReal.ofReal (p * A)) →
        ∀ t : ℝ, 1 ≤ t →
          P {ω | ENNReal.ofReal (t * (2 * Real.exp 1 * d * A)) < X ω} ≤
            ENNReal.ofReal (Real.exp (-t))) :=
  ⟨fun h _ hp => Foundations.lintegral_rpow_le_of_tail hX hA h hp,
    fun h => graphNode_l_drift_tail_of_moments hd hX hA h⟩

end IsotropicDrift.GraphNodes

end
