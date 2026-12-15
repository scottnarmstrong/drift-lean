/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Construction.LocalRules
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Restriction σ-algebras for composition of local rules (Section 6)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The restriction of a field pair to `U`, measured by its local integrals (Section 6). -/
@[reducible] noncomputable def fieldPairSigma (U : Set (PDE.Vec d)) : MeasurableSpace (FieldPair d) :=
  MeasurableSpace.comap (fun F : FieldPair d => localIntegrals U F.values) inferInstance

/-- The `σ`-algebra of the restriction of a state to `U`: the local integrals of `(ρ, h)` and the
counts of labels and pending entries meeting `U` in measurable mark sets (Section 6). -/
@[reducible] noncomputable def stateSigma (U : Set (PDE.Vec d)) : MeasurableSpace (State d) :=
  (fieldPairSigma U).comap State.fields ⊔
    (⨆ (E : Set (Label d)) (_ : MeasurableSet E),
      MeasurableSpace.comap (fun st : State d => (labelsMeeting U st.labels ∩ E).encard) ⊤) ⊔
    ⨆ (E : Set (PendingEntry d)) (_ : MeasurableSet E),
      MeasurableSpace.comap (fun st : State d => (pendingMeeting U st.pending ∩ E).encard) ⊤


/-- The restriction of an event family to the lattice points in `U` (Section 6). -/
@[reducible] noncomputable def eventSigma (U : Set (PDE.Vec d)) :
    MeasurableSpace ((Fin d → ℤ) → Prop) :=
  ⨆ (y : Fin d → ℤ) (_ : latticePoint y ∈ U),
    MeasurableSpace.comap (fun E : (Fin d → ℤ) → Prop => E y) ⊤

/-- The joint restriction of finitely many states and event families, and of the realization
through level `m`, to the same set `U` (Section 6). A field pair can be included as a state
with empty label and pending families. -/
@[reducible] noncomputable def localInputSigma (Lam : ℝ) (m k l : ℕ) (U : Set (PDE.Vec d)) :
    MeasurableSpace ((Fin k → State d) × (Fin l → (Fin d → ℤ) → Prop) × RealSpace d Lam) :=
  @Prod.instMeasurableSpace _ _
    (@MeasurableSpace.pi (Fin k) (fun _ => State d) (fun _ => stateSigma U))
    (@Prod.instMeasurableSpace _ _
      (@MeasurableSpace.pi (Fin l) (fun _ => (Fin d → ℤ) → Prop) (fun _ => eventSigma U))
      (realSigmaOn Lam m U))

end IsotropicDrift.Construction

end
