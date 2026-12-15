/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Sobolev.W1p.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import PDEFoundation.Sobolev.W1p.ZeroBoundary
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import IsotropicDrift.Frozen.Defs.AvgLpNorm

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift

variable {d : ℕ}

/-- The volume-normalized dual norm `‖w‖_{W̲^{-1,∞}(U)} = sup{|⨍_U w φ| : φ ∈ W^{1,1}_0(U),
‖∇φ‖_{L̲¹(U)} ≤ 1}` (`e.ind.negative`). The supremum runs over the `φ` with `wφ` integrable on `U`,
which is every admissible `φ` when `w` is bounded on `U`. -/
noncomputable def negNorm (U : Set (PDE.Vec d)) (w : PDE.Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : PDE.W1pFunction U 1) (_ : φ.HasSupportedSmoothApproximation)
    (_ : avgLpNorm 1 U (fun x => PDE.vecEuclideanNorm (φ.grad x)) ≤ 1)
    (_ : IntegrableOn (fun x => w x * φ x) U),
    ENNReal.ofReal |⨍ x in U, w x * φ x|

end IsotropicDrift

end
