/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# `p.update`, Step 7: Minkowski's inequality for the normalized norm

The normalized norm `‖·‖_{L̲^q(U)}` of a sum of a.e. strongly measurable functions is at most the
sum of the norms, and `‖c f‖ = c ‖f‖` for `c ≥ 0`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction.UpdateStep7

variable {d : ℕ}

theorem avgLpNorm_add_le' {q : ℝ≥0∞} (hq : 1 ≤ q) {U : Set (PDE.Vec d)} {f g : PDE.Vec d → ℝ} :
    avgLpNorm q U (fun y => f y + g y) ≤ avgLpNorm q U f + avgLpNorm q U g := by
  unfold avgLpNorm
  exact eLpNorm_add_le (f := f) (g := g) hq

theorem avgLpNorm_const_mul {q : ℝ≥0∞} {U : Set (PDE.Vec d)} {c : ℝ} (hc : 0 ≤ c)
    (f : PDE.Vec d → ℝ) :
    avgLpNorm q U (fun y => c * f y) = ENNReal.ofReal c * avgLpNorm q U f := by
  unfold avgLpNorm
  have h : (fun y => c * f y) = c • f := rfl
  rw [h, eLpNorm_const_smul, Real.enorm_eq_ofReal hc]

end IsotropicDrift.Construction.UpdateStep7

end
