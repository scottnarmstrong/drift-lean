/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Vector

/-!
# Restriction of measurable random fields to a subtype of parameters

The per-index claims about a listed random set are made over the parameters `{ω | j ∈ S ω}` of the
measurable event on which the index is present.  Measurable random fields restrict to it.
-/

public section

open MeasureTheory IsotropicDrift.Foundations.MeasFields

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {E : Set Ω}

/-- A measurable random field restricted to a subtype of parameters. -/
theorem measField_subtype {F : Ω → PDE.Vec d → ℝ} (hF : MeasField F) :
    MeasField (fun ω : E => F ω) :=
  MeasField.of_hasMeasVersion (hF.hasMeasVersion.subtype _) fun ω => hF.locallyIntegrable ω.1

/-- A measurable random vector field restricted to a subtype of parameters. -/
theorem measVecField_subtype {F : Ω → PDE.Vec d → PDE.Vec d} (hF : MeasVecField F) :
    MeasVecField (fun ω : E => F ω) := fun i => measField_subtype (hF i)

/-- A measurable random matrix field restricted to a subtype of parameters. -/
theorem measMatField_subtype {A : Ω → PDE.Vec d → PDE.Mat d} (hA : MeasMatField A) :
    MeasMatField (fun ω : E => A ω) := fun i j => measField_subtype (hA i j)

end IsotropicDrift.Proofs.UpdateMeasStep

end
