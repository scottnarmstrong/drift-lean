/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.BoundedBorel
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Point values of a continuous function from ball averages

A continuous function is the limit of its averages over the balls `B̄_{1/(n+1)}(q) ∩ U` about a
point `q` of the open set `U`. The averages are values of the local integrals over the bounded
Borel sets `B̄_{1/(n+1)}(q) ∩ U ⊆ U`, which is how the point values `ρ_j(q)` become measurable for the
σ-algebra of a local state (Section 14, `M_j` measurable as in the proof of
`l.separated`(i)).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The radii `1/(n+1)`. -/
@[expose] noncomputable def ballRadius (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem ballRadius_pos (n : ℕ) : 0 < ballRadius n := by
  unfold ballRadius
  positivity

theorem tendsto_ballRadius : Tendsto ballRadius atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- The bounded Borel set `B̄_{1/(n+1)}(q) ∩ U`. -/
@[expose] noncomputable def ballDatumAt (U : Set (PDE.Vec d)) (hU : MeasurableSet U) (q : PDE.Vec d)
    (n : ℕ) : BoundedBorel U :=
  ⟨closedBall q (ballRadius n) ∩ U, measurableSet_closedBall.inter hU,
    isBounded_closedBall.subset inter_subset_left, inter_subset_right⟩

/-- The ball average of `f` at the scale `1/(n+1)` through the local integral over the datum. -/
@[expose] noncomputable def ballAverageAt (U : Set (PDE.Vec d)) (hU : MeasurableSet U) (q : PDE.Vec d)
    (n : ℕ) (s : BoundedBorel U → ℝ) : ℝ :=
  (volume.real (ballDatumAt U hU q n).1)⁻¹ * s (ballDatumAt U hU q n)

/-- The averages of a continuous function over small balls converge to its value. -/
theorem tendsto_ballAverageAt {U : Set (PDE.Vec d)} (hU : IsOpen U) {q : PDE.Vec d} (hq : q ∈ U)
    {f : PDE.Vec d → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ballAverageAt U hU.measurableSet q n (fun E => ∫ x in E.1, f x)) atTop
      (𝓝 (f q)) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU q hq
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.1 hf.continuousAt (δ / 2) (half_pos hδ)
  obtain ⟨N, hN⟩ := (tendsto_ballRadius.eventually (gt_mem_nhds (lt_min hε hη))).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  have hr := hN n hn
  have hrε : ballRadius n < ε := lt_of_lt_of_le hr (min_le_left _ _)
  have hrη : ballRadius n < η := lt_of_lt_of_le hr (min_le_right _ _)
  have hsubU : closedBall q (ballRadius n) ⊆ U := fun y hy =>
    hsub (lt_of_le_of_lt (mem_closedBall.mp hy) hrε)
  have hset : (ballDatumAt U hU.measurableSet q n).1 = closedBall q (ballRadius n) := by
    simp only [ballDatumAt, inter_eq_left.2 hsubU]
  have hpos : 0 < volume.real (closedBall q (ballRadius n)) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume q (ballRadius_pos n)).ne'
      measure_closedBall_lt_top.ne
  have hint : IntegrableOn f (closedBall q (ballRadius n)) :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hdiff : ∀ y ∈ closedBall q (ballRadius n), ‖f y - f q‖ ≤ δ / 2 := by
    intro y hy
    have := hcont (lt_of_le_of_lt (mem_closedBall.mp hy) hrη)
    rw [Real.dist_eq] at this
    exact (Real.norm_eq_abs _ ▸ this.le)
  unfold ballAverageAt
  simp only [hset]
  have : Fact (volume (closedBall q (ballRadius n)) < ⊤) := ⟨measure_closedBall_lt_top⟩
  have hI : ∫ x in closedBall q (ballRadius n), f x =
      (∫ x in closedBall q (ballRadius n), (f x - f q)) +
        volume.real (closedBall q (ballRadius n)) * f q := by
    rw [integral_sub hint (integrable_const _), setIntegral_const, smul_eq_mul]
    ring
  rw [Real.dist_eq, hI, mul_add, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, add_sub_cancel_right]
  have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedBall q (ballRadius n))
    (f := fun x => f x - f q) measure_closedBall_lt_top hdiff
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc (volume.real (closedBall q (ballRadius n)))⁻¹ *
        |∫ x in closedBall q (ballRadius n), (f x - f q)|
      ≤ (volume.real (closedBall q (ballRadius n)))⁻¹ * (δ / 2 * volume.real (closedBall q (ballRadius n))) := by
        gcongr
        exact hbd
    _ = δ / 2 := by field_simp
    _ < δ := half_lt_self hδ

end IsotropicDrift.Construction

end
