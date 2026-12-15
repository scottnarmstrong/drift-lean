/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Frozen.Defs.Cube
public import PDEFoundation.Ambient.EuclideanNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Volumes and normalized norms (Section 14)

Volumes of the cube `4U` and of Euclidean balls, and the comparison
`‖f‖_{L̲^p(B)} ≤ (|A|/|B|)^{1/p} ‖f‖_{L̲^p(A)}` for `B ⊆ A`, used for
`‖Δ‖_{L̲^{2d}(B_{2s})} ≤ C (R/s)^{1/2} ‖Δ‖_{L̲^{2d}(4U)}`.
Partly ported from the module (`Moments3/Norms.lean`, same statements).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The open cube `x + R □₀` is the sup-norm ball of radius `R/2`. -/
theorem sparse_cube_eq_ball (x : Vec d) {R : ℝ} (hR : 0 < R) :
    IsotropicDrift.cube x R = Metric.ball x (R / 2) := by
  ext y
  rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)]
  simp only [IsotropicDrift.cube, mem_pi, mem_univ, forall_true_left, mem_Ioo, Real.dist_eq,
    abs_lt]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]

/-- The volume of an open cube. -/
theorem sparse_volume_cube (x : Vec d) {R : ℝ} (hR : 0 < R) :
    volume (IsotropicDrift.cube x R) = ENNReal.ofReal (R ^ d) := by
  rw [sparse_cube_eq_ball x hR, Real.volume_pi_ball _ (by positivity), Fintype.card_fin]
  congr 1; ring

/-- The cube of side `2t/√d` about `x` lies in the Euclidean ball `B_t(x)`. -/
theorem sparse_cube_subset_eBall (hd : 0 < d) (x : Vec d) {t : ℝ} (ht : 0 < t) :
    IsotropicDrift.cube x (2 * t / Real.sqrt d) ⊆ IsotropicDrift.eBall x t := by
  intro y hy
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  rw [sparse_cube_eq_ball x (by positivity), Metric.mem_ball, dist_eq_norm] at hy
  have h1 := vecEuclideanNorm_le_sqrt_natCast_mul_norm (y - x)
  have h2 : Real.sqrt d * ‖y - x‖ < Real.sqrt d * (2 * t / Real.sqrt d / 2) :=
    mul_lt_mul_of_pos_left hy hsd
  have h3 : Real.sqrt d * (2 * t / Real.sqrt d / 2) = t := by field_simp
  change vecEuclideanNorm (y - x) < t
  linarith only [h1, h2, h3]

/-- `|B_t(x)| ≥ (2t/√d)^d`. -/
theorem sparse_le_volume_eBall (hd : 0 < d) (x : Vec d) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal ((2 * t / Real.sqrt d) ^ d) ≤ volume (IsotropicDrift.eBall x t) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  rw [← sparse_volume_cube x (by positivity)]
  exact measure_mono (sparse_cube_subset_eBall hd x ht)

/-- The Euclidean ball has finite volume. -/
theorem sparse_volume_eBall_ne_top (x : Vec d) {t : ℝ} (ht : 0 < t) :
    volume (IsotropicDrift.eBall x t) ≠ ∞ := by
  have hsub : IsotropicDrift.eBall x t ⊆ Metric.ball x t := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt (norm_le_vecEuclideanNorm _) hy
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [Real.volume_pi_ball _ ht]
  exact ENNReal.ofReal_ne_top

end IsotropicDrift.Construction

end
