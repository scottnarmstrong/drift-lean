/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.RemovalTuple
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
import IsotropicDrift.Foundations.Clearing.RemovalLinearity

/-! # The output current as a linear map of the input pair -/

public section

open Set MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE

/-- A choice of solutions to the fixed triangular system defines the
linear current of Section 8. Local solution representatives
give the same ambient Lebesgue class. -/
theorem exists_linearMap_of_removalTuples {d k : ℕ} {ι : Type*} [Fintype ι]
    (Data : Submodule ℝ ((Vec d → ℝ) × (Vec d → Vec d)))
    (date : ι → Fin k) (W : ι → Set (Vec d)) (hW : ∀ i, MeasurableSet (W i))
    (ζ : ι → Vec d → ℝ) (h : Data → ι → Vec d → Vec d)
    (hSolve : ∀ a : Data, IsRemovalTuple date W ζ a.val.1 a.val.2 (h a)) (j : Fin k)
    (t : ℝ≥0∞)
    (hMem : ∀ a : Data, GradMemLpOn univ t
      (incomingCurrent (fun i => (date i).val) ζ a.val.2 (h a) j k)) :
    ∃ T : Data →ₗ[ℝ] HilbertVectorLp (univ : Set (Vec d)) t,
      ∀ a, ⇑(T a) =ᵐ[volume]
        toHilbertVecField (incomingCurrent (fun i => (date i).val) ζ a.val.2 (h a) j k) := by
  let G (a : Data) := incomingCurrent (fun i => (date i).val) ζ a.val.2 (h a) j k
  let A (a : Data) := (hMem a).toHilbertVectorLp
  have hA (a : Data) : ⇑(A a) =ᵐ[volumeOn (univ : Set (Vec d))] toHilbertVecField (G a) :=
    (hMem a).coeFn_toHilbertVectorLp
  refine ⟨{ toFun := A, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro a b
    have h' : IsRemovalTuple date W ζ ((a + b).val.1 - b.val.1) ((a + b).val.2 - b.val.2) (h a) := by
      simpa only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, add_sub_cancel_right] using hSolve a
    have he := (hSolve (a + b)).sub_current (hSolve b) h' hW j
    simp only [Submodule.coe_add, Prod.snd_add, add_sub_cancel_right] at he
    change G (a + b) - G b =ᵐ[volume] G a at he
    have he' : G (a + b) =ᵐ[volumeOn (univ : Set (Vec d))] (G a + G b) := by
      rw [volumeOn, Measure.restrict_univ]
      filter_upwards [he] with x hx
      exact sub_eq_iff_eq_add.mp hx
    apply Lp.ext
    filter_upwards [hA (a + b), Lp.coeFn_add (A a) (A b), hA a, hA b, he'] with x hx hsum ha hb hG
    rw [hx, hsum, Pi.add_apply, ha, hb]
    change (G (a + b) x).toHilbertVec = (G a x).toHilbertVec + (G b x).toHilbertVec
    rw [hG]
    ext i
    rfl
  · intro c a
    have h' : IsRemovalTuple date W ζ (c • a.val.1) (c • a.val.2) (h (c • a)) := hSolve (c • a)
    have he := (hSolve a).smul_current c h' hW j
    have he' : G (c • a) =ᵐ[volumeOn (univ : Set (Vec d))] (c • G a) := by
      rw [volumeOn, Measure.restrict_univ]
      exact he.symm
    change A (c • a) = c • A a
    apply Lp.ext
    filter_upwards [hA (c • a), Lp.coeFn_smul c (A a), hA a, he'] with x hx hsm ha hc
    rw [hx, hsm, Pi.smul_apply, ha]
    change (G (c • a) x).toHilbertVec = c • (G a x).toHilbertVec
    rw [hc]
    ext i
    rfl
  · intro a
    change ⇑(A a) =ᵐ[volume] toHilbertVecField (G a)
    simpa only [volumeOn, Measure.restrict_univ] using hA a

end IsotropicDrift.Foundations.Clearing
