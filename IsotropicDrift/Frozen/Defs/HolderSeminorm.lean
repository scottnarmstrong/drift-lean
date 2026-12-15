/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real

@[expose] public section

open scoped ENNReal

namespace IsotropicDrift

variable {d : ℕ}

/-- The Hölder seminorm `[f]_{C^{0,s}(U)}`, with the Euclidean distance. -/
noncomputable def holderSeminorm (U : Set (PDE.Vec d)) (s : ℝ) (f : PDE.Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ (x ∈ U) (y ∈ U) (_ : x ≠ y),
    ENNReal.ofReal (|f x - f y| / PDE.vecEuclideanNorm (x - y) ^ s)

end IsotropicDrift

end
