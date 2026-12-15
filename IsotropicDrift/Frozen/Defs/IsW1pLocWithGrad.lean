/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Basic.ENNReal.Real
public import PDEFoundation.Sobolev.W1p.Local

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift

variable {d : ℕ}

/-- `u ∈ W^{1,p}_loc(ℝ^d)` with weak gradient `Du ∈ L^p_loc(ℝ^d)`. -/
def IsW1pLocWithGrad (p : ℝ≥0∞) (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d) : Prop :=
  PDE.W1pLoc Set.univ p u ∧ PDE.HasWeakGradientOn Set.univ u Du ∧
    ∀ K : Set (PDE.Vec d), IsCompact K → ∀ i : Fin d, MemLp (fun x => Du x i) p (volume.restrict K)

end IsotropicDrift

end
