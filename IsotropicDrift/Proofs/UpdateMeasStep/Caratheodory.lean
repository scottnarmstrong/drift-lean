/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Vector
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Continuous measurable random fields are jointly measurable (Section 11)

A measurable random field `F` (`MeasField`) all of whose realizations are *continuous* is a
Carathéodory function: for each point `x` the value `F ω x` is the limit of the ball averages
`⨍_{B_r(x)} F ω`, which are measurable in `ω` (local integrals over bounded Borel sets), and `F ω`
is continuous in `x`.  Hence `(ω, x) ↦ F ω x` is jointly measurable.  This is how a continuous
representative is read off its almost-everywhere class (the output pair of `d.update`, `ρ_n`, `h_n`).

* `measurable_uncurry_of_continuous_measField`
* `measurable_uncurry_of_continuous_measMatField`
-/

public section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace IsotropicDrift.Proofs.UpdateMeasStep

open IsotropicDrift.Foundations.MeasFields

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The ball averages of a continuous function converge to its value. -/
theorem tendsto_ballAverage_of_continuous {f : PDE.Vec d → ℝ} (hf : Continuous f)
    (x : PDE.Vec d) :
    Tendsto (fun k : ℕ => (volume (ball x (1 / ((k : ℝ) + 1)))).toReal⁻¹ *
      ∫ y in ball x (1 / ((k : ℝ) + 1)), f y) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuous_iff.1 hf x (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun k hk => ?_⟩
  set r : ℝ := 1 / ((k : ℝ) + 1) with hr
  have hrpos : 0 < r := by positivity
  have hrδ : r < δ := by
    have h1 : 1 / δ < (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith only [hN, this]
    rw [hr, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at h1
    linarith only [h1]
  have hvpos : 0 < (volume (ball x r)).toReal := by
    rw [ENNReal.toReal_pos_iff]
    exact ⟨Metric.measure_ball_pos volume x hrpos, measure_ball_lt_top⟩
  have hint : IntegrableOn f (ball x r) volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hsub : (∫ y in ball x r, f y) - (volume (ball x r)).toReal * f x =
      ∫ y in ball x r, (f y - f x) := by
    rw [integral_sub hint (integrableOn_const measure_ball_lt_top.ne), setIntegral_const]
    simp [Measure.real, smul_eq_mul]
  have hbd : ‖∫ y in ball x r, (f y - f x)‖ ≤ ε / 2 * (volume (ball x r)).toReal := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := ball x r) (C := ε / 2)
      measure_ball_lt_top (fun y hy => by
        rw [Real.norm_eq_abs]
        have := hδf y (lt_trans (mem_ball.1 hy) hrδ)
        rw [Real.dist_eq] at this
        exact this.le)
    simpa [Measure.real, mul_comm] using this
  rw [Real.dist_eq]
  have hE : (volume (ball x r)).toReal⁻¹ * (∫ y in ball x r, f y) - f x =
      (volume (ball x r)).toReal⁻¹ * ∫ y in ball x r, (f y - f x) := by
    rw [← hsub]
    field_simp
  rw [hE, abs_mul, abs_of_pos (inv_pos.2 hvpos)]
  rw [← Real.norm_eq_abs]
  calc (volume (ball x r)).toReal⁻¹ * ‖∫ y in ball x r, (f y - f x)‖
      ≤ (volume (ball x r)).toReal⁻¹ * (ε / 2 * (volume (ball x r)).toReal) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.2 hvpos.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **A continuous measurable random field is jointly measurable.** -/
theorem measurable_uncurry_of_continuous_measField {F : Ω → PDE.Vec d → ℝ} (hF : MeasField F)
    (hc : ∀ ω, Continuous (F ω)) : Measurable (Function.uncurry F) := by
  have hx : ∀ x : PDE.Vec d, Measurable fun ω => F ω x := by
    intro x
    refine measurable_of_tendsto_metrizable (f := fun (k : ℕ) ω =>
      (volume (ball x (1 / ((k : ℝ) + 1)))).toReal⁻¹ * ∫ y in ball x (1 / ((k : ℝ) + 1)), F ω y)
      (fun k => ?_) (tendsto_pi_nhds.2 fun ω => tendsto_ballAverage_of_continuous (hc ω) x)
    exact (hF.measurable_setIntegral _ measurableSet_ball isBounded_ball).const_mul _
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (x : PDE.Vec d) ω => F ω x)
    (fun ω => hc ω) hx
  exact h.comp measurable_swap

/-- A continuous measurable random matrix field is jointly measurable. -/
theorem measurable_uncurry_of_continuous_measMatField {A : Ω → PDE.Vec d → PDE.Mat d}
    (hA : MeasMatField A) (hc : ∀ ω, Continuous (A ω)) : Measurable (Function.uncurry A) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have := measurable_uncurry_of_continuous_measField (hA i j)
    (fun ω => (continuous_apply j).comp ((continuous_apply i).comp (hc ω)))
  exact this

/-- A continuous measurable random vector field is jointly measurable. -/
theorem measurable_uncurry_of_continuous_measVecField {A : Ω → PDE.Vec d → PDE.Vec d}
    (hA : MeasVecField A) (hc : ∀ ω, Continuous (A ω)) : Measurable (Function.uncurry A) := by
  refine measurable_pi_iff.2 fun i => ?_
  exact measurable_uncurry_of_continuous_measField (hA i)
    (fun ω => (continuous_apply i).comp (hc ω))

end IsotropicDrift.Proofs.UpdateMeasStep

end
