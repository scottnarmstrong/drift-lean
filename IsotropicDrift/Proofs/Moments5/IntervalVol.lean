/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.BoundaryIntervals
public import PDEFoundation.Geometry.AxisBox
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Boundary intervals and the cube `V` (Section 14)

The length of the boundary interval `I_j = [min_{∂H_j} log v, max_{∂H_j} log v]` is at most any
bound on the oscillation of `log v` on `∂H_j`; and the open axis cube `V` is the sup-norm ball, whose
frontier is the sup-norm sphere.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.Truncation

variable {d : ℕ}

/-- **Length of a boundary interval.** -/
theorem sparse_interval_volume_le {g : Vec d → ℝ} {P : Set (Vec d)} (hP : IsCompact (frontier P))
    (hg : ContinuousOn (Real.log ∘ g) (frontier P)) {B : ℝ}
    (hB : ∀ x ∈ frontier P, ∀ y ∈ frontier P, |Real.log (g x) - Real.log (g y)| ≤ B) :
    volume (boundaryLogInterval g P) ≤ ENNReal.ofReal B := by
  by_cases hne : (frontier P).Nonempty
  · obtain ⟨x, hx, y, hy, -, -, heq⟩ := exists_boundaryLogInterval_endpoints hP hne hg
    rw [heq, Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB y hy x hx))
  · have : boundaryLogInterval g P = ∅ := by simp [boundaryLogInterval, hne]
    rw [this, measure_empty]
    exact bot_le

/-- The open axis cube is the sup-norm ball (for a positive half-side). -/
theorem sparse_axisCube_eq_ball (x : Vec d) {R : ℝ} (hR : 0 < R) :
    centeredAxisCube x R = Metric.ball x R := by
  ext y
  rw [Metric.mem_ball, dist_pi_lt_iff hR]
  simp only [centeredAxisCube, axisBox, mem_pi, mem_univ, forall_true_left, mem_Ioo, Real.dist_eq,
    abs_lt]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]

/-- The frontier of the open axis cube is the sup-norm sphere. -/
theorem sparse_frontier_axisCube (x : Vec d) {R : ℝ} (hR : 0 < R) (hd : 0 < d) :
    frontier (centeredAxisCube x R) = {z | ‖z - x‖ = R} := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Vec d) := inferInstance
  rw [sparse_axisCube_eq_ball x hR, frontier_ball x hR.ne']
  ext z
  simp

end IsotropicDrift.Construction

end
