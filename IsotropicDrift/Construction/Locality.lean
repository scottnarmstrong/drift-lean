/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Construction.Configurations
public import IsotropicDrift.Construction.State
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.LatticePoint
public import IsotropicDrift.Frozen.Defs.ShiftField
public import IsotropicDrift.Frozen.Defs.LabelTranslate
public import IsotropicDrift.Frozen.Defs.EBall
public import Homogenization.Geometry.SignedPermutation

/-!
# Locality and covariance (Section 6)
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The labels whose nominal ball meets `U`. -/
def labelsMeeting (U : Set (PDE.Vec d)) (H : Set (Label d)) : Set (Label d) :=
  {β ∈ H | (eBall β.center β.radius ∩ U).Nonempty}

/-- The pending entries whose base meets `U`. -/
def pendingMeeting (U : Set (PDE.Vec d)) (Pend : Set (PendingEntry d)) : Set (PendingEntry d) :=
  {e ∈ Pend | (eBall e.baseCenter e.baseRadius ∩ U).Nonempty}

/-- (Loc) for a state-valued rule at level `m` with reach `R`: for every bounded open `U`, the
local integrals of `(ρ, h)` over `U` and the counts of labels and pending entries meeting `U` in
every measurable set of marks are `F_m(U^{(R)})`-measurable on the realization space. -/
def IsLocalState (Lam : ℝ) (m : ℕ) (R : ℝ) (st : Realization d → State d) : Prop :=
  ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
    Measurable[realSigmaOn Lam m (thicken R U)]
      (fun ω : RealSpace d Lam => localIntegrals U (st ω.1).fields.values) ∧
    (∀ E : Set (Label d), MeasurableSet E →
      Measurable[realSigmaOn Lam m (thicken R U)]
        (fun ω : RealSpace d Lam => (labelsMeeting U (st ω.1).labels ∩ E).encard)) ∧
    ∀ E : Set (PendingEntry d), MeasurableSet E →
      Measurable[realSigmaOn Lam m (thicken R U)]
        (fun ω : RealSpace d Lam => (pendingMeeting U (st ω.1).pending ∩ E).encard)

/-- (Loc) for a family of events: `E(y) ∈ F_m(y + 2R□₀)`. -/
def IsLocalEvents (Lam : ℝ) (m : ℕ) (R : ℝ) (E : (Fin d → ℤ) → Realization d → Prop) : Prop :=
  ∀ y : Fin d → ℤ,
    MeasurableSet[realSigmaOn Lam m (cube (latticePoint y) (2 * R))]
      {ω : RealSpace d Lam | E y ω.1}

/-- Move the base center and the sites in the owner's mark by the same map (Section 6). -/
noncomputable def PendingEntry.mapCenters (f : PDE.Vec d → PDE.Vec d) (e : PendingEntry d) : PendingEntry d :=
  ⟨e.kind, ⟨e.owner.date, e.owner.sites.image f⟩, f e.baseCenter, e.baseRadius⟩

/-- The pending entry seen in the signed-permuted realization (Section 6). -/
noncomputable def PendingEntry.perm (R : PDE.Mat d) (e : PendingEntry d) : PendingEntry d :=
  e.mapCenters (PDE.matVecMul R.transpose)

/-- The field pair seen in the translated realization, including the translated weak
gradients (Section 6). -/
def FieldPair.shift (z : Fin d → ℤ) (F : FieldPair d) : FieldPair d :=
  ⟨shiftField z F.rho, shiftField z F.drho, shiftField z F.h,
    fun i j => shiftField z (F.dh i j)⟩

/-- The state seen in the translated realization `ω(· + z)` (Section 6). -/
def State.shift (z : Fin d → ℤ) (st : State d) : State d :=
  ⟨st.fields.shift z, Label.translate (-latticePoint z) '' st.labels,
    PendingEntry.mapCenters (· - latticePoint z) '' st.pending⟩

/-- The field pair seen in the signed-permuted realization. Each gradient is pulled back
by `Rᵗ`, with the matrix entries also mixed according to `h ↦ Rᵗ h(R·) R` (Section 6). -/
noncomputable def FieldPair.perm (R : PDE.Mat d) (F : FieldPair d) : FieldPair d :=
  ⟨fun x => F.rho (PDE.matVecMul R x),
    fun x => PDE.matVecMul R.transpose (F.drho (PDE.matVecMul R x)),
    fun x => R.transpose * F.h (PDE.matVecMul R x) * R,
    fun i j x => ∑ k : Fin d, ∑ l : Fin d,
      (R k i * R l j) • PDE.matVecMul R.transpose (F.dh k l (PDE.matVecMul R x))⟩

/-- The state seen in `ω^R`. Centers of labels, pending bases and marked sites move by `Rᵗ`
(Section 6). -/
noncomputable def State.perm (R : PDE.Mat d) (st : State d) : State d :=
  ⟨st.fields.perm R,
    (fun β : Label d => (⟨PDE.matVecMul R.transpose β.center, β.radius, β.generation⟩ :
      Label d)) '' st.labels,
    PendingEntry.perm R '' st.pending⟩

/-- Equality of states on the values `(ρ, h, ℋ, 𝒫)` of the local rule (Section 6).
The values of weak gradients may depend on the choice of representative. -/
def State.SameValues (st st' : State d) : Prop :=
  st.fields.rho = st'.fields.rho ∧ st.fields.h = st'.fields.h ∧
    st.labels = st'.labels ∧ st.pending = st'.pending

/-- (Eqv) for translations, on the values `(ρ, h, ℋ, 𝒫)` (Section 6). -/
def IsShiftCovariantState (st : Realization d → State d) : Prop :=
  ∀ (z : Fin d → ℤ) (ω : Realization d),
    (st (ω.shift z)).SameValues ((st ω).shift z)

/-- (Eqv) for signed permutations, on the values `(ρ, h, ℋ, 𝒫)` (Section 6). -/
def IsPermCovariantState (st : Realization d → State d) : Prop :=
  ∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R → ∀ ω : Realization d,
    (st (ω.perm R)).SameValues ((st ω).perm R)

/-- (Eqv) for event families: `E(y)(ω(·+z)) = E(y+z)(ω)` and `E(y)(ω^R) = E(Ry)(ω)`. -/
def IsCovariantEvents (E : (Fin d → ℤ) → Realization d → Prop) : Prop :=
  (∀ (z y : Fin d → ℤ) (ω : Realization d), E y (ω.shift z) ↔ E (y + z) ω) ∧
  ∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
    ∀ (y y' : Fin d → ℤ), latticePoint y' = PDE.matVecMul R (latticePoint y) →
      ∀ ω : Realization d, E y (ω.perm R) ↔ E y' ω


end IsotropicDrift.Construction

end
