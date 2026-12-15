/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import IsotropicDrift.Frozen.Defs.ShiftField
public import IsotropicDrift.Frozen.Defs.BoundedBorel
public import IsotropicDrift.Frozen.Defs.RestrictField

@[expose] public section

open MeasureTheory

namespace IsotropicDrift

variable {d : ℕ}

/-- The fields `F i` are jointly stationary with the environment: the joint law of `(a, b₀, b₁, …)`
and the `F i`, as `L¹_loc` fields, is invariant under the integer translations. The paper's
covariant random fields are local rules, Borel functions of the realization, so they have this
property by (A1) (Section 6). -/
def IsJointlyStationary {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
    (F : ι → Ω → PDE.Vec d → ℝ) : Prop :=
  ∀ z : Fin d → ℤ,
    P.map (fun ω =>
        (restrictField Set.univ (shiftField z (a ω)) (fun k => shiftField z (bs k ω)),
          fun (i : ι) (E : BoundedBorel (Set.univ : Set (PDE.Vec d))) =>
            ∫ x in E.1, shiftField z (F i ω) x)) =
      P.map (fun ω =>
        (restrictField Set.univ (a ω) (fun k => bs k ω),
          fun (i : ι) (E : BoundedBorel (Set.univ : Set (PDE.Vec d))) => ∫ x in E.1, F i ω x))

end IsotropicDrift

end
