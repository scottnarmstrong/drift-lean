/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorMaximal
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
public import PDEFoundation.Sobolev.ClassicalGradient
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Strong exterior gradient estimate

Section 4 of an earlier version. Strong maximal boundedness turns (E.1) and the
pointwise bound into the (L^p) gradient estimate on the obstacle side,
for any (p>s), in particular (s=3/2).
-/

public section

open MeasureTheory Set Metric PDE Filter
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.Extension

/-- Compare the explicit Euclidean gradient norm with the native
operator norm of the derivative. -/
theorem vecEuclideanNorm_classicalGradient_le {d : ℕ} (f : Vec d → ℝ) (x : Vec d) :
    vecEuclideanNorm (classicalGradient f x) ≤ Real.sqrt (d : ℝ) * ‖fderiv ℝ f x‖ := by
  apply (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have hi : ‖basisVec i‖ = 1 := by simp [basisVec, Pi.norm_single]
  simpa only [classicalGradient, hi, mul_one] using (fderiv ℝ f x).le_opNorm (basisVec i)

/-- The Euclidean norm of the classical gradient is a measurable function. -/
theorem measurable_norm_classicalGradient {d : ℕ} (f : Vec d → ℝ) :
    Measurable (fun x => vecEuclideanNorm (classicalGradient f x)) := by
  apply continuous_vecEuclideanNorm.measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_fderiv_apply_const ℝ f (basisVec i)

/-- Localized gradient bound on the open obstacle from (E.1) and exterior
density. The constant depends only on the displayed numerical parameters. -/
theorem exists_eLpNorm_exteriorFill_gradient_obstacle_le (d : ℕ) (K : ℝ≥0)
    {θ s p A P : ℝ} (hθ : 0 < θ) (hs : 1 ≤ s) (hp : s < p)
    (hA : 4 / 3 ≤ A) (hP : 0 ≤ P) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {E U V : Set (Vec d)} {η u G : Vec d → ℝ} {q : ℝ≥0∞},
      E.Nonempty → MeasurableSet E → MeasurableSet U → MeasurableSet V →
      LipschitzWith K η → ContDiff ℝ 1 η →
      (∀ z, η z ∈ Icc (0 : ℝ) 1) →
      EqOn η 1 (euclideanBall 0 2) → EqOn η 0 (euclideanBall 0 3)ᶜ →
      (∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
        (volume (euclideanBall z r ∩ E)).toReal) →
      (∀ x ∈ U \ closure E, euclideanBall x (3 * A * exteriorDepth E x) ⊆ V) →
      1 ≤ q → MemLp u q (volumeOn (V ∩ E)) →
      MemLp G (ENNReal.ofReal p) (volumeOn (V ∩ E)) →
      (∀ x ∈ U \ closure E, ∃ a : ℝ,
        eLpNorm (fun y => u y - a) (ENNReal.ofReal s)
            (volumeOn (euclideanBall x (3 * exteriorDepth E x) ∩ E)) ≤
          ENNReal.ofReal (P * exteriorDepth E x) *
            eLpNorm G (ENNReal.ofReal s)
              (volumeOn (euclideanBall x (3 * A * exteriorDepth E x) ∩ E))) →
      eLpNorm (fun x => vecEuclideanNorm (classicalGradient (exteriorFill E η u) x))
          (ENNReal.ofReal p) (volumeOn (U \ closure E)) ≤
        C * eLpNorm G (ENNReal.ofReal p) (volumeOn (V ∩ E)) := by
  let L := θ / (6 : ℝ) ^ d
  let B := ENNReal.ofReal (((K : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / L) * (1 + L⁻¹) * P) *
    ENNReal.ofReal (A ^ d) ^ (1 / s)
  let D := ENNReal.ofReal (Real.sqrt (d : ℝ)) * B
  let S := ENNReal.ofReal (2 * (((3 : ℝ) ^ d * (p / s) / (p / s - 1)) ^ (1 / (p / s)))) ^
    (1 / s)
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hA₀ : 0 < A := by linarith
  have hB : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hs₀.le) ENNReal.ofReal_ne_top)
  have hD : D < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB
  have hS : S < ⊤ := ENNReal.rpow_lt_top_of_nonneg
    (one_div_nonneg.mpr hs₀.le) ENNReal.ofReal_ne_top
  refine ⟨D * S, ENNReal.mul_lt_top hD hS, ?_⟩
  intro E U V η u G q hne hE hU hV hlip hη hbounds hone hzero hdens hobs hq hu hG hosc
  let g := (V ∩ E).indicator G
  have hg : MemLp g (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict (hV.inter hE)).2 hG
  have hddepth : ∀ᵐ x ∂(volume : Measure (Vec d)), DifferentiableAt ℝ (exteriorDepth E) x :=
    (lipschitzWith_exteriorDepth hne).ae_differentiableAt
  have hpt : ∀ᵐ x ∂volumeOn (U \ closure E),
      ‖vecEuclideanNorm (classicalGradient (exteriorFill E η u) x)‖ₑ ≤
        D * ‖powerBallMaximal s g x‖ₑ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec d)))
      (hU.diff isClosed_closure.measurableSet), ae_restrict_of_ae hddepth] with x hx hdx
    let t := exteriorDepth E x
    have ht : 0 < t := exteriorDepth_pos hne hx.2
    have hobs₄ : euclideanBall x (4 * t) ⊆ V := by
      apply (euclideanBall_subset_of_center_norm_add_le (by positivity : 0 < 4 * t)
        (by positivity : 0 < 3 * A * t) ?_).trans (hobs x hx)
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
      nlinarith only [mul_le_mul_of_nonneg_right hA ht.le]
    have hμ₄ : volumeOn (euclideanBall x (4 * t) ∩ E) ≤ volumeOn (V ∩ E) :=
      Measure.restrict_mono (inter_subset_inter_left _ hobs₄) le_rfl
    have hμ' : volumeOn (euclideanBall x (3 * A * t) ∩ E) ≤ volumeOn (V ∩ E) :=
      Measure.restrict_mono (inter_subset_inter_left _ (hobs x hx)) le_rfl
    have : IsFiniteMeasure (volumeOn (euclideanBall x (4 * t) ∩ E)) :=
      isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
        (volume_euclideanBall_ne_top _ (by positivity)) (measure_mono inter_subset_left))
    have huint := (hu.mono_measure hμ₄).integrable hq
    have hpoint := enorm_fderiv_exteriorFill_le_powerBallMaximal hne hE hx.2 hlip hη
      hbounds hone hzero hθ hdens hdx huint hs hA₀ hP (hobs x hx)
      (hG.aestronglyMeasurable.mono_measure hμ') (hosc x hx)
    rw [enorm_eq_self, Real.enorm_eq_ofReal (vecEuclideanNorm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal (vecEuclideanNorm_classicalGradient_le _ _)).trans ?_
    change _ ≤ (ENNReal.ofReal (Real.sqrt (d : ℝ)) * B) * powerBallMaximal s g x
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm, mul_assoc]
    exact mul_le_mul_right hpoint _
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (ENNReal.ofReal p)
    (measurable_norm_classicalGradient _).aestronglyMeasurable hpt).trans ?_
  change D * _ ≤ (D * S) * _
  rw [mul_assoc D S, ← eLpNorm_indicator_eq_eLpNorm_restrict (hV.inter hE)]
  exact mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (eLpNorm_powerBallMaximal_le hs₀ hp hg)) _

end IsotropicDrift.Foundations.Extension
