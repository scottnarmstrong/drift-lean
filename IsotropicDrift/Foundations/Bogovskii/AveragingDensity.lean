/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.AffineVolume
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Compact smooth averaging densities

The Bogovskiĭ operators on round balls and star-shaped
annular sectors, and the overlap corrections in Section 7 of an earlier version.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Every nonempty open region admits a nonnegative mass-one smooth
density with compact support in that region. -/
theorem exists_contDiff_integral_eq_one_tsupport_subset {d : ℕ}
    {U : Set (Vec d)} (hU : IsOpen U) (hUn : U.Nonempty) :
    ∃ θ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ U ∧ (∀ x, 0 ≤ θ x) ∧ (∫ x, θ x) = 1 := by
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hsmall : Metric.closedBall x (r / 2) ⊆ U := fun y hy =>
    hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (by linarith)))
  have hx' : {x} ⊆ Metric.ball x (r / 2) :=
    singleton_subset_iff.mpr (Metric.mem_ball_self (by positivity))
  obtain ⟨η, hη, hηrange, hηsupp, hxone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      Metric.isOpen_ball isClosed_singleton hx'
  have hηsub : tsupport η ⊆ Metric.closedBall x (r / 2) := by
    apply closure_minimal (hηsupp ▸ Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hηc : HasCompactSupport η := (isCompact_closedBall x (r / 2)).of_isClosed_subset isClosed_closure hηsub
  have hηi : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hηc
  have hηn (y : Vec d) : 0 ≤ η y := (hηrange (mem_range_self y)).1
  let M := ∫ y, η y
  have hM : 0 < M :=
    integral_pos_of_integrable_nonneg_nonzero hη.continuous hηi hηn
      (by rw [(hxone x).mp (mem_singleton x)]; exact one_ne_zero)
  refine ⟨fun y => M⁻¹ * η y, contDiff_const.mul hη, hηc.mul_left, ?_, ?_, ?_⟩
  · exact tsupport_mul_subset_right.trans (hηsub.trans hsmall)
  · exact fun y => mul_nonneg (inv_nonneg.mpr hM.le) (hηn y)
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hM.ne'

end IsotropicDrift.Foundations.Bogovskii
