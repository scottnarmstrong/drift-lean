/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import IsotropicDrift.Frozen.Defs.Cube

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace IsotropicDrift

variable {d : ℕ}

/-- The drift `b` is the limit of the `b_m` in `L^{2d}_loc`, almost surely
(Section 1). It exists and is unique almost everywhere under (A3), by
`exists_driftLimit`. -/
def IsDriftLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (b : Ω → PDE.Vec d → PDE.Vec d) : Prop :=
  ∀ᵐ ω ∂P, AEStronglyMeasurable (b ω) volume ∧ ∀ R : ℝ,
    Tendsto (fun m => eLpNorm (fun x => PDE.vecEuclideanNorm (bs m ω x - b ω x)) (2 * d : ℕ)
      (volume.restrict (cube 0 R))) atTop (𝓝 0)

end IsotropicDrift

end
