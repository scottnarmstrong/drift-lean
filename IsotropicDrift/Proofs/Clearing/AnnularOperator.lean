/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Clearing.AnnularFormula
import IsotropicDrift.Foundations.Clearing.AnnularLinearity
import IsotropicDrift.Foundations.Clearing.RemovalLinearity
import IsotropicDrift.Proofs.Clearing.Localization
import IsotropicDrift.Proofs.Clearing.AnnularPadding
import Mathlib.Tactic.Linarith

/-! # The finite local annular operator as an almost-everywhere class -/

@[expose] public section

open PDE Set MeasureTheory Filter IsotropicDrift.Foundations
open scoped ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.Clearing IsotropicDrift.Foundations.Poincare

variable {d : ℕ}

/-- The finite list of physical retained labels in the padded annulus. -/
noncomputable def annularEncounterList (Bs : Set (Label d)) (x : Vec d) (R : ℝ) :
    Finset (Label d) := by
  classical
  exact if h : (labelsMeeting (clearAplus x R) Bs).Finite then h.toFinset else ∅

theorem annularEncounterList_eq {Bs : Set (Label d)} {x : Vec d} {R : ℝ}
    (F : Finset (Label d)) (h : (↑F : Set (Label d)) = labelsMeeting (clearAplus x R) Bs) :
    annularEncounterList Bs x R = F := by
  have hf : (labelsMeeting (clearAplus x R) Bs).Finite := h ▸ F.finite_toSet
  simp only [annularEncounterList, dite_eq_left hf]
  exact Finset.coe_injective (hf.coe_toFinset.trans h.symm)

/-- Exactly the labels processed by the removal recursion from the closed annulus. -/
def annularProcessed (F : Finset (Label d)) (x : Vec d) (R : ℝ) (k : ℕ) : Set F :=
  removalProcessed (fun a : F => a.val.center) (fun a => a.val.radius)
    (fun a => a.val.generation) k (closure (clearA x R))

/-- The generation of a processed ball as a date in the finite recursion. -/
def annularDate {F : Finset (Label d)} {x : Vec d} {R : ℝ} {k : ℕ}
    (a : annularProcessed F x R k) : Fin k :=
  ⟨a.val.val.generation, a.property.2.1⟩

/-- The radial cutoff entering the removal recursion at a label. -/
noncomputable def annularCutoff (a : Label d) : Vec d → ℝ :=
  canonicalBallCutoff a.center (9 * a.radius / 8) (3 * a.radius / 2)

/-- The physical crescent of a processed ball in the finite recursion. -/
def annularCrescent {F : Finset (Label d)} {x : Vec d} {R : ℝ} {k : ℕ}
    (a : annularProcessed F x R k) : Set (Vec d) :=
  let D (l : F) := euclideanClosedBall l.val.center l.val.radius
  let O := ⋃ i : {i : F // i ∉ annularProcessed F x R k}, D i.val
  euclideanBall a.val.val.center (2 * a.val.val.radius) \
    (D a.val ∪ olderObstacle (fun l : annularProcessed F x R k => (annularDate l).val)
      (fun l => D l.val) O (annularDate a))

theorem isOpen_annularCrescent {F : Finset (Label d)} {x : Vec d} {R : ℝ} {k : ℕ}
    (a : annularProcessed F x R k) : IsOpen (annularCrescent a) := by
  unfold annularCrescent olderObstacle
  refine (isOpen_euclideanBall _ _).sdiff
    ((isClosed_euclideanClosedBall _ _).union ?_)
  exact (isClosed_iUnion_of_finite fun _ => isClosed_euclideanClosedBall _ _).union
    (isClosed_iUnion_of_finite fun _ => isClosed_euclideanClosedBall _ _)

/-- The seed and Neumann correction equations of the finite annular construction. -/
def HasAnnularCurrentFormula (F : Finset (Label d)) (x : Vec d) (R : ℝ) (k : ℕ)
    (f : Vec d → ℝ) (G : Vec d → Vec d) : Prop :=
  let P := annularProcessed F x R k
  letI : Fintype P := Fintype.ofFinite P
  ∃ (u : H1Function (clearA x R)) (h : P → Vec d → Vec d),
    let G₀ := (clearA x R).indicator u.grad
    let ζ (i : P) := annularCutoff i.val.val
    Neumann.IsWeakSolution u f 0 ∧ IsRemovalTuple annularDate annularCrescent ζ f G₀ h ∧
    G = incomingCurrent (fun i : P => (annularDate i).val) ζ G₀ h 8 k

/-- The current returned by the equations when they have a solution. -/
noncomputable def annularCurrentOfFormula (F : Finset (Label d)) (x : Vec d) (R : ℝ) (k : ℕ)
    (f : Vec d → ℝ) : Vec d → Vec d := by
  classical
  exact if h : ∃ G, HasAnnularCurrentFormula F x R k f G then h.choose else 0

/-- Every solution of the finite formula is represented by the chosen field
up to a null set. The result also allows equivalent source representatives. -/
theorem annular_formula_ae_unique {F : Finset (Label d)} {x : Vec d} {R : ℝ} {k : ℕ}
    {f f' : Vec d → ℝ} {G G' : Vec d → Vec d}
    (hf : f =ᵐ[volume] f') (hG : HasAnnularCurrentFormula F x R k f G)
    (hG' : HasAnnularCurrentFormula F x R k f' G') : G =ᵐ[volume] G' := by
  classical
  let P := annularProcessed F x R k
  let : Fintype P := Fintype.ofFinite P
  let date : P → Fin k := annularDate
  let ζ (i : P) := annularCutoff i.val.val
  let W : P → Set (Vec d) := annularCrescent
  obtain ⟨u, h, hU, hTuple, rfl⟩ := hG
  obtain ⟨v, l, hV, hTuple', rfl⟩ := hG'
  let A := clearA x R
  let J := A.indicator u.grad
  let J' := A.indicator v.grad
  have hAm : MeasurableSet A := (isOpen_eAnnulus _ _ _).measurableSet
  have hJJ : J =ᵐ[volume] J' := (ae_eq_restrict_iff_indicator_ae_eq hAm).mp
    ((isWeakSolution_congr_zeroFlux (hf.filter_mono ae_restrict_le) hU).ae_eq_grad hV)
  have he (i : P) : h i =ᵐ[volume] l i := by
    generalize hm : k - (date i : ℕ) = m
    induction m using Nat.strong_induction_on generalizing i with
    | h m ih =>
      have hold (j : {j : P // date i < date j}) : h j.val =ᵐ[volume] l j.val :=
        ih (k - (date j.val : ℕ))
          (by have hi := (date i).isLt; have H := j.property; change (date i : ℕ) < date j.val at H; omega)
          j.val rfl
      have hae : ∀ᵐ y ∂volume, ∀ j : {j : P // date i < date j}, h j.val y = l j.val y :=
        ae_all_iff.mpr hold
      have hinc : incomingCurrent (fun j : P => (date j).val) ζ J h (date i) k =ᵐ[volume]
          incomingCurrent (fun j : P => (date j).val) ζ J' l (date i) k := by
        filter_upwards [hJJ, hae] with y hy hy'
        rw [incomingCurrent_eq_sum_older, incomingCurrent_eq_sum_older, hy]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by rw [hy' ⟨j, (Finset.mem_filter.mp hj).2⟩]
      obtain ⟨uᵢ, huᵢ, huSol⟩ := hTuple i
      obtain ⟨vᵢ, hvᵢ, hvSol⟩ := hTuple' i
      have hf' : cutoffSource (ζ i) f (incomingCurrent (fun j : P => (date j).val) ζ J h (date i) k)
          =ᵐ[volumeOn (W i)]
          cutoffSource (ζ i) f' (incomingCurrent (fun j : P => (date j).val) ζ J' l (date i) k) := by
        filter_upwards [hinc.filter_mono ae_restrict_le, hf.filter_mono ae_restrict_le] with y hy hy'
        simp only [cutoffSource, hy, hy']
      rw [huᵢ, hvᵢ, ← ae_eq_restrict_iff_indicator_ae_eq (isOpen_annularCrescent i).measurableSet]
      exact (isWeakSolution_congr_zeroFlux hf' huSol).ae_eq_grad hvSol
  have hcor : ∀ᵐ y ∂volume, ∀ i : P, h i y = l i y := ae_all_iff.mpr he
  filter_upwards [hcor, hJJ] with y hy hy'
  change incomingCurrent (fun i : P => (date i).val) ζ J h 8 k y =
    incomingCurrent (fun i : P => (date i).val) ζ J' l 8 k y
  simp only [incomingCurrent, hy, hy']

/-- The chosen representative solves the finite formula whenever the
configuration and the datum admit a solution. -/
theorem annularCurrentOfFormula_spec {F : Finset (Label d)} {x : Vec d} {R : ℝ} {k : ℕ}
    {f : Vec d → ℝ} (h : ∃ G, HasAnnularCurrentFormula F x R k f G) :
    HasAnnularCurrentFormula F x R k f (annularCurrentOfFormula F x R k f) := by
  rw [annularCurrentOfFormula, dite_eq_left h]
  exact h.choose_spec

end IsotropicDrift.Construction
