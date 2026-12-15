/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Measurable arithmetic on `PDE.Mat d`

`PDE.Mat d = Matrix (Fin d) (Fin d) ℝ` carries the measurable space of the product; the pointwise
sum, difference and scalar multiplication are jointly measurable (they are those of
`Fin d → Fin d → ℝ`).  These instances are used to sum matrix valued random fields.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ}

instance instMeasurableAdd₂Mat : MeasurableAdd₂ (PDE.Mat d) :=
  inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))

instance instMeasurableSub₂Mat : MeasurableSub₂ (PDE.Mat d) :=
  inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))

instance instMeasurableSMul₂Mat : MeasurableSMul₂ ℝ (PDE.Mat d) :=
  inferInstanceAs (MeasurableSMul₂ ℝ (Fin d → Fin d → ℝ))

instance instMeasurableSingletonClassMat : MeasurableSingletonClass (PDE.Mat d) :=
  inferInstanceAs (MeasurableSingletonClass (Fin d → Fin d → ℝ))

end IsotropicDrift.Proofs.UpdateMeasStep

end
