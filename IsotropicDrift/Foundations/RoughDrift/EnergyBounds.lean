/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients

/-!
# Sobolev and energy bounds for zero-trace tests

Ordinary-volume Sobolev and Hölder bounds used in the proof of Lemma `l.rough`(i).
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.RoughDrift

variable {d : ℕ} {U : Set (Vec d)}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The Euclidean gradient seminorm agrees with the norm of the gradient class. -/
theorem euclideanFieldELpNormOn_two_eq_enorm {G : Vec d → Vec d} (hG : MemVectorL2On U G) :
    euclideanFieldELpNormOn U 2 G = ‖hG.toHilbertVectorLp‖ₑ := by
  rw [GradMemLpOn.toHilbertVectorLp, Lp.enorm_toLp]
  exact (eLpNorm_toHilbertVecField_eq (volumeOn U) 2 G
    (aemeasurable_pi_iff.2 fun i => (hG i).aemeasurable).aestronglyMeasurable).symm

/-- Hölder's estimate for an integral of a scalar product of conjugate functions. -/
theorem abs_integral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f g : X → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_lintegral_enorm hfg.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hfg.aestronglyMeasurable, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) ?_
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := p) (q := q) (r := 1)
      (· * ·) 1 continuous_mul hf.aestronglyMeasurable hg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [nnnorm_mul, one_mul])

/-- Localizing a zero-trace test to a measurable set gains the corresponding
power of the restricted volume in every subcritical exponent. -/
theorem eLpNorm_indicator_h10_le (hd : 3 ≤ d) {p : ℝ≥0∞} (hp : p ≤ sobolevTwoStar d)
    (φ : H10Function U) {S : Set (Vec d)} (hS : MeasurableSet S) :
    eLpNorm (S.indicator φ.toH1Function.toFun) p (volumeOn U) ≤
      (zeroBoundarySobolevConstantTwo d : ℝ≥0∞) *
        euclideanFieldELpNormOn U 2 φ.toH1Function.grad *
          (volumeOn U) S ^ (1 / p.toReal - 1 / (sobolevTwoStar d : ℝ≥0∞).toReal) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS]
  calc
    _ ≤ eLpNorm φ.toH1Function.toFun (sobolevTwoStar d) ((volumeOn U).restrict S) *
        ((volumeOn U).restrict S) univ ^ (1 / p.toReal - 1 / (sobolevTwoStar d : ℝ≥0∞).toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp φ.toH1Function.memL2.aestronglyMeasurable.restrict
    _ ≤ _ := by
      rw [Measure.restrict_apply_univ]
      exact mul_le_mul_left
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (eLpNormOn_sobolevTwoStar_le_euclideanFieldELpNormOn hd φ)) _

/-- A genuinely subcritical exponent gives a positive volume exponent in Hölder's estimate. -/
theorem subcritical_volume_exponent_pos {p : ℝ≥0∞} (hp0 : 0 < p) (hp : p < sobolevTwoStar d) :
    0 < 1 / p.toReal - 1 / (sobolevTwoStar d : ℝ≥0∞).toReal := by
  have htop : (sobolevTwoStar d : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  exact sub_pos.mpr (one_div_lt_one_div_of_lt
    (ENNReal.toReal_pos hp0.ne' (hp.trans (lt_top_iff_ne_top.mpr htop)).ne)
    ((ENNReal.toReal_lt_toReal (hp.trans (lt_top_iff_ne_top.mpr htop)).ne htop).mpr hp))

/-- An energy function with zero-trace and vanishing energy gradient vanishes almost everywhere. -/
theorem ae_eq_zero_of_grad_norm_zero (hd : 3 ≤ d) (φ : H10Function U)
    (hgrad : ‖φ.toH1Function.gradMemL2.toHilbertVectorLp‖ = 0) :
    φ.toH1Function.toFun =ᵐ[volumeOn U] 0 := by
  have hnorm := eLpNormOn_sobolevTwoStar_le_euclideanFieldELpNormOn hd φ
  rw [euclideanFieldELpNormOn_two_eq_enorm φ.toH1Function.gradMemL2,
    enorm_eq_zero.mpr (norm_eq_zero.mp hgrad), mul_zero] at hnorm
  have hp : (sobolevTwoStar d : ℝ≥0∞) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (fact_testExponent hd).out |>.trans
      (testExponent_lt_twoStar hd))
  exact (eLpNorm_eq_zero_iff hp).mp
    (le_antisymm hnorm bot_le)

end IsotropicDrift.Foundations.RoughDrift
