/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Sobolev.H1.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory

namespace IsotropicDrift

variable {d : ℕ}

/-- The problem has a solution, unique almost everywhere in `U`. -/
def UniquelySolvable {U : Set (PDE.Vec d)} (Sol : PDE.H1Function U → Prop) : Prop :=
  (∃ u, Sol u) ∧ ∀ u v, Sol u → Sol v → u.toFun =ᵐ[volume.restrict U] v.toFun

end IsotropicDrift

end
