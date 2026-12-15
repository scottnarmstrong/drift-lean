/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run

/-!
# States and field pairs which agree up to null sets of the weak gradients

Two runs of the construction agree in the values `ρ, h` and in the labels and pending
families, but their weak gradients agree only a.e. (Section 6). This file records that
relation, and the quantities of the construction which do not see the difference.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Equal values, a.e. equal weak gradients. -/
structure FieldPair.AEEq (F G : FieldPair d) : Prop where
  rho : F.rho = G.rho
  h : F.h = G.h
  drho : F.drho =ᵐ[volume] G.drho
  dh : ∀ i j, F.dh i j =ᵐ[volume] G.dh i j

/-- Equal labels, pending family and field values, a.e. equal weak gradients. -/
structure State.AEEq (s t : State d) : Prop where
  fields : s.fields.AEEq t.fields
  labels : s.labels = t.labels
  pending : s.pending = t.pending

theorem FieldPair.AEEq.rfl (F : FieldPair d) : F.AEEq F :=
  ⟨Eq.refl _, Eq.refl _, EventuallyEq.rfl, fun _ _ => EventuallyEq.rfl⟩

theorem FieldPair.AEEq.symm {F G : FieldPair d} (h : F.AEEq G) : G.AEEq F :=
  ⟨h.rho.symm, h.h.symm, h.drho.symm, fun i j => (h.dh i j).symm⟩

theorem State.AEEq.rfl (s : State d) : s.AEEq s :=
  ⟨FieldPair.AEEq.rfl _, Eq.refl _, Eq.refl _⟩

theorem State.AEEq.symm {s t : State d} (h : s.AEEq t) : t.AEEq s :=
  ⟨h.fields.symm, h.labels.symm, h.pending.symm⟩

/-- The residual only sees the weak gradients up to null sets. -/
theorem FieldPair.AEEq.residual {F G : FieldPair d} (h : F.AEEq G) (ω : Realization d)
    (m : ℕ) : F.residual ω m =ᵐ[volume] G.residual ω m := by
  have hdh : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ i j, F.dh i j x = G.dh i j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => h.dh i j
  filter_upwards [h.drho, hdh] with x hρ hH
  funext j
  simp only [FieldPair.residual, gaugedDrift, hρ, h.rho, hH]

theorem State.AEEq.residual {s t : State d} (h : s.AEEq t) (ω : Realization d) (m : ℕ) :
    s.residual ω m =ᵐ[volume] t.residual ω m :=
  h.fields.residual ω m

theorem State.AEEq.coeff_eq {s t : State d} (h : s.AEEq t) (ω : Realization d) :
    s.coeff ω = t.coeff ω := by
  simp only [State.coeff, h.fields.rho, h.fields.h]

/-- The cube coefficient of Section 10 does not read the weak gradients. -/
theorem State.AEEq.cubeCoeff_eq {s t : State d} (h : s.AEEq t) (p : ConstructionParams d)
    (ω : Realization d) (σ : ℝ) (Q : Set (PDE.Vec d)) :
    cubeCoeff p.K (holes p s.labels) s ω σ Q = cubeCoeff p.K (holes p t.labels) t ω σ Q := by
  unfold cubeCoeff
  rw [h.coeff_eq, h.labels, h.pending]

end IsotropicDrift.Construction

end
