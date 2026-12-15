/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
import IsotropicDrift.Proofs.UpdateStep7.Cover

/-!
# `hdec`: from plain to normalized norms on the cubes `W ⊆ W^+`

On a cube of side `s` the plain `L^{2d}` norm is `√s` times the normalized one. A bound
`‖f‖_{L^{2d}(W)} ≤ M ‖g‖_{L^{2d}(W^+)}` for `W` of side `T` and `W^+` of side `T + 4r ≤ 5T` gives
`T ‖f‖_{L̲^{2d}(W)} ≤ √5 M · T ‖g‖_{L̲^{2d}(W^+)}`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem dec_avg_of_eLpNorm (hd : 0 < d) {T r : ℝ} (hr : 0 < r) (hrT : r ≤ T) (x : PDE.Vec d)
    (f g : PDE.Vec d → ℝ) {M : ℝ≥0∞}
    (h : eLpNorm f ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict (cube x T)) ≤
      M * eLpNorm g ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict (cube x (T + 4 * r)))) :
    ENNReal.ofReal T * avgLpNorm (2 * d : ℕ) (cube x T) f ≤
      M * ENNReal.ofReal (Real.sqrt 5) *
        (ENNReal.ofReal T * avgLpNorm (2 * d : ℕ) (cube x (T + 4 * r)) g) := by
  have hT : 0 < T := hr.trans_le hrT
  have hT4 : 0 < T + 4 * r := by linarith only [hT, hr]
  rw [UpdateStep7.eLpNorm_cube_eq hd x hT, UpdateStep7.eLpNorm_cube_eq hd x hT4] at h
  have hsq : ENNReal.ofReal T = ENNReal.ofReal (Real.sqrt T) * ENNReal.ofReal (Real.sqrt T) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hT.le]
  have hsq5 : Real.sqrt T * Real.sqrt (T + 4 * r) ≤ Real.sqrt 5 * T := by
    rw [← Real.sqrt_mul hT.le]
    calc Real.sqrt (T * (T + 4 * r)) ≤ Real.sqrt (5 * T ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [hrT, hr, hT])
      _ = Real.sqrt 5 * T := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hT.le]
  calc ENNReal.ofReal T * avgLpNorm (2 * d : ℕ) (cube x T) f
      = ENNReal.ofReal (Real.sqrt T) * (ENNReal.ofReal (Real.sqrt T) *
          avgLpNorm (2 * d : ℕ) (cube x T) f) := by rw [← mul_assoc, ← hsq]
    _ ≤ ENNReal.ofReal (Real.sqrt T) * (M * (ENNReal.ofReal (Real.sqrt (T + 4 * r)) *
          avgLpNorm (2 * d : ℕ) (cube x (T + 4 * r)) g)) := by gcongr
    _ = M * (ENNReal.ofReal (Real.sqrt T * Real.sqrt (T + 4 * r)) *
          avgLpNorm (2 * d : ℕ) (cube x (T + 4 * r)) g) := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; ring
    _ ≤ M * (ENNReal.ofReal (Real.sqrt 5 * T) *
          avgLpNorm (2 * d : ℕ) (cube x (T + 4 * r)) g) := by
        gcongr
    _ = M * ENNReal.ofReal (Real.sqrt 5) *
        (ENNReal.ofReal T * avgLpNorm (2 * d : ℕ) (cube x (T + 4 * r)) g) := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; ring

end IsotropicDrift.Construction

end
