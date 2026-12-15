/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Foundations.Blackwell.Coordinates
import IsotropicDrift.Foundations.Blackwell.Main

/-!
# Local rules from global measurability and local determinacy (Section 6)

Each (**Loc**) clause follows from two facts: the observable is `F_m(ℝ^d)`-measurable on the
realization space, and it depends only on the restriction of `(a, b₀, …, b_m)` to the enlarged
set `U^{(R)}` (or to the window `y + 2R□₀`).

* `isLocalFieldPair_of_determined`
* `isLocalState_of_determined`
* `isLocalEvents_of_determined`
* `isLocalReal_of_determined`
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {Lam R : ℝ} {m : ℕ}

/-- The enlargement `U^{(R)}` of an open set is open. -/
private theorem blackwell_isOpen_thicken (R : ℝ) {U : Set (PDE.Vec d)} (hU : IsOpen U) :
    IsOpen (thicken R U) := by
  have h : {x : PDE.Vec d | ∃ y ∈ U, dist x y < R} = ⋃ y ∈ U, Metric.ball y R := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Metric.mem_ball, exists_prop]
  unfold thicken
  rw [h]
  exact hU.union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)

/-- Cubes are open. -/
private theorem blackwell_isOpen_cube (x : PDE.Vec d) (R : ℝ) : IsOpen (cube x R) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

/-- A field pair rule is local at level `m` with reach `R` if its local integrals are globally
measurable and determined by the restriction of the realization to `U^{(R)}`. -/
theorem isLocalFieldPair_of_determined {F : Realization d → FieldPair d}
    (hmeas : ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
      Measurable[realSigmaOn Lam m univ]
        (fun ω : RealSpace d Lam => localIntegrals U (F ω.1).values))
    (hdet : ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
      ∀ ω ω' : RealSpace d Lam, ω.1.a =ᵐ[volume.restrict (thicken R U)] ω'.1.a →
        (∀ k ≤ m, ω.1.b k =ᵐ[volume.restrict (thicken R U)] ω'.1.b k) →
        localIntegrals U (F ω.1).values = localIntegrals U (F ω'.1).values) :
    IsLocalFieldPair Lam m R F := fun U hU hb =>
  measurable_realSigmaOn_of_determined (blackwell_isOpen_thicken R hU) (hmeas U hU hb)
    (hdet U hU hb)

/-- A state rule is local at level `m` with reach `R` if the local integrals of `(ρ, h)` and the
counts of labels and pending entries meeting `U` are globally measurable and determined by the
restriction of the realization to `U^{(R)}`. -/
theorem isLocalState_of_determined {st : Realization d → State d}
    (hfields : ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
      Measurable[realSigmaOn Lam m univ]
        (fun ω : RealSpace d Lam => localIntegrals U (st ω.1).fields.values))
    (hlabels : ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
      ∀ E : Set (Label d), MeasurableSet E →
        Measurable[realSigmaOn Lam m univ]
          (fun ω : RealSpace d Lam => (labelsMeeting U (st ω.1).labels ∩ E).encard))
    (hpending : ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
      ∀ E : Set (PendingEntry d), MeasurableSet E →
        Measurable[realSigmaOn Lam m univ]
          (fun ω : RealSpace d Lam => (pendingMeeting U (st ω.1).pending ∩ E).encard))
    (hdet : ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
      ∀ ω ω' : RealSpace d Lam, ω.1.a =ᵐ[volume.restrict (thicken R U)] ω'.1.a →
        (∀ k ≤ m, ω.1.b k =ᵐ[volume.restrict (thicken R U)] ω'.1.b k) →
        localIntegrals U (st ω.1).fields.values = localIntegrals U (st ω'.1).fields.values ∧
        (∀ E : Set (Label d), MeasurableSet E →
          (labelsMeeting U (st ω.1).labels ∩ E).encard =
            (labelsMeeting U (st ω'.1).labels ∩ E).encard) ∧
        ∀ E : Set (PendingEntry d), MeasurableSet E →
          (pendingMeeting U (st ω.1).pending ∩ E).encard =
            (pendingMeeting U (st ω'.1).pending ∩ E).encard) :
    IsLocalState Lam m R st := fun U hU hb =>
  have hV := blackwell_isOpen_thicken R hU
  ⟨measurable_realSigmaOn_of_determined hV (hfields U hU hb)
      fun ω ω' ha hbk => (hdet U hU hb ω ω' ha hbk).1,
    fun E hE => measurable_realSigmaOn_of_determined hV (hlabels U hU hb E hE)
      fun ω ω' ha hbk => (hdet U hU hb ω ω' ha hbk).2.1 E hE,
    fun E hE => measurable_realSigmaOn_of_determined hV (hpending U hU hb E hE)
      fun ω ω' ha hbk => (hdet U hU hb ω ω' ha hbk).2.2 E hE⟩

/-- An event family is local at level `m` with reach `R` if its events are globally measurable
and `E(y)` is determined by the restriction of the realization to `y + 2R□₀`. -/
theorem isLocalEvents_of_determined {E : (Fin d → ℤ) → Realization d → Prop}
    (hmeas : ∀ y : Fin d → ℤ,
      MeasurableSet[realSigmaOn Lam m univ] {ω : RealSpace d Lam | E y ω.1})
    (hdet : ∀ y : Fin d → ℤ, ∀ ω ω' : RealSpace d Lam,
      ω.1.a =ᵐ[volume.restrict (cube (latticePoint y) (2 * R))] ω'.1.a →
      (∀ k ≤ m, ω.1.b k =ᵐ[volume.restrict (cube (latticePoint y) (2 * R))] ω'.1.b k) →
      (E y ω.1 ↔ E y ω'.1)) :
    IsLocalEvents Lam m R E := fun y =>
  measurableSet_realSigmaOn_of_determined (blackwell_isOpen_cube _ _).measurableSet (hmeas y)
    (hdet y)

/-- A point-indexed family of quantities is local at level `m` with reach `R` if each `f x` is
globally measurable and determined by the restriction of the realization to `x + 2R□₀`. -/
theorem isLocalReal_of_determined {β : Type*} [MeasurableSpace β]
    {f : PDE.Vec d → Realization d → β}
    (hmeas : ∀ x : PDE.Vec d,
      Measurable[realSigmaOn Lam m univ] (fun ω : RealSpace d Lam => f x ω.1))
    (hdet : ∀ x : PDE.Vec d, ∀ ω ω' : RealSpace d Lam,
      ω.1.a =ᵐ[volume.restrict (cube x (2 * R))] ω'.1.a →
      (∀ k ≤ m, ω.1.b k =ᵐ[volume.restrict (cube x (2 * R))] ω'.1.b k) →
      f x ω.1 = f x ω'.1) :
    IsLocalReal Lam m R f := fun x =>
  measurable_realSigmaOn_of_determined (blackwell_isOpen_cube _ _) (hmeas x) (hdet x)

end IsotropicDrift.Construction

end
