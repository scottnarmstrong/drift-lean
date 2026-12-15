/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.AnnularExpansion

/-!
# Linearity of the annular lift on a fixed encounter family

Section 4 of an earlier version, proof step
`p.current.lift#linearity`. Every local correction is a Neumann
gradient, so it is independent of the representative of the solved
potential. The descending equations propagate uniqueness and the
difference identity.
-/

public section

open Set MeasureTheory PDE Filter
open scoped BigOperators ENNReal

namespace IsotropicDrift.Foundations.Clearing

open Poincare Neumann

variable {d N : ℕ} {ι : Type*} [Fintype ι]

/-- The triangular expansion is linear in the round seed and the
corrections on a fixed geometry. -/
theorem incomingCurrent_sub (date : ι → ℕ) (ζ : ι → Vec d → ℝ)
    (G F : Vec d → Vec d) (w v : ι → Vec d → Vec d) (j k : ℕ) :
    incomingCurrent date ζ (G - F) (fun i => w i - v i) j k =
      incomingCurrent date ζ G w j k - incomingCurrent date ζ F v j k := by
  funext x
  simp only [incomingCurrent, Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]
  abel

omit [Fintype ι] in
/-- A single Neumann gradient is linear in its source. -/
theorem isWeakSolution_sub_zeroFlux {U : Set (Vec d)}
    {u v : H1Function U} {f g : Vec d → ℝ}
    (hu : IsWeakSolution u f 0) (hv : IsWeakSolution v g 0) :
    IsWeakSolution (u - v) (f - g) 0 := by
  refine ⟨hu.1.sub hv.1, hu.2.1, ?_⟩
  intro w
  have hin (X Y : Vec d → Vec d) (hX : GradMemLpOn U 2 X) (hY : GradMemLpOn U 2 Y) :
      Integrable (fun x => vecDot (X x) (Y x)) (volumeOn U) := by
    unfold vecDot
    exact integrable_finsetSum _ (fun i _ => integrableOn_mul_of_memL2On (hX i) (hY i))
  have hleft : (fun x => vecDot ((u - v).grad x) (w.grad x)) =
      fun x => vecDot (u.grad x) (w.grad x) - vecDot (v.grad x) (w.grad x) := by
    funext x
    simp only [H1Function.sub_grad, Pi.sub_apply, vecDot, sub_mul, Finset.sum_sub_distrib]
  have hright : (fun x => (f - g) x * w.toFun x) = fun x => f x * w x - g x * w x := by
    funext x
    exact sub_mul _ _ _
  have hu' := hu.2.2 w
  have hv' := hv.2.2 w
  simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero, add_zero] at hu' hv' ⊢
  -- Keep the native dot products folded while using linearity of integration.
  change (∫ x in U, vecDot ((u - v).grad x) (w.grad x)) = ∫ x in U, (f - g) x * w x
  change (∫ x in U, vecDot (u.grad x) (w.grad x)) = ∫ x in U, f x * w x at hu'
  change (∫ x in U, vecDot (v.grad x) (w.grad x)) = ∫ x in U, g x * w x at hv'
  rw [hleft, hright, integral_sub (hin _ _ u.gradMemL2 w.gradMemL2) (hin _ _ v.gradMemL2 w.gradMemL2),
    integral_sub (integrableOn_mul_of_memL2On hu.1 w.memL2)
      (integrableOn_mul_of_memL2On hv.1 w.memL2), hu', hv']

omit [Fintype ι] in
private theorem cutoffSource_sub (ζ f g : Vec d → ℝ) (J K : Vec d → Vec d) :
    cutoffSource ζ (f - g) (J - K) = cutoffSource ζ f J - cutoffSource ζ g K := by
  funext x
  simp only [cutoffSource, vecDot, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

omit [Fintype ι] in
/-- A change of source representative preserves the weak Neumann equation. -/
theorem isWeakSolution_congr_zeroFlux {U : Set (Vec d)}
    {u : H1Function U} {f g : Vec d → ℝ}
    (he : f =ᵐ[volumeOn U] g) (h : IsWeakSolution u f 0) :
    IsWeakSolution u g 0 := by
  refine ⟨h.1.ae_eq he, h.2.1, fun w => ?_⟩
  have hsrc : (fun x => f x * w x) =ᵐ[volumeOn U] (fun x => g x * w x) :=
    he.mono fun x hx => congrArg (fun y => y * w x) hx
  exact (h.2.2 w).trans (by rw [integral_congr_ae hsrc])

/-- On the fixed encounter list, the difference of the two solved
tuples solves the crescent equations for the difference of the data. -/
theorem annular_difference_solves (date : ι → Fin N) (C : ι → Set (Vec d))
    (ζ : ι → Vec d → ℝ) (f g : Vec d → ℝ) (G F : Vec d → Vec d)
    (w v : ι → Vec d → Vec d)
    (hw : ∀ i, ∃ u : H1Function (C i), w i = (C i).indicator u.grad ∧
      IsWeakSolution u (cutoffSource (ζ i) f (incomingCurrent (fun j => (date j).val) ζ G w (date i) N)) 0)
    (hv : ∀ i, ∃ u : H1Function (C i), v i = (C i).indicator u.grad ∧
      IsWeakSolution u (cutoffSource (ζ i) g (incomingCurrent (fun j => (date j).val) ζ F v (date i) N)) 0) :
    ∀ i, ∃ u : H1Function (C i), w i - v i = (C i).indicator u.grad ∧
      IsWeakSolution u (cutoffSource (ζ i) (f - g)
        (incomingCurrent (fun j => (date j).val) ζ (G - F) (fun j => w j - v j) (date i) N)) 0 := by
  intro i
  obtain ⟨u, hu, hU⟩ := hw i
  obtain ⟨z, hz, hZ⟩ := hv i
  refine ⟨u - z, ?_, ?_⟩
  · funext x
    rw [hu, hz, H1Function.sub_grad, Pi.sub_apply]
    by_cases hx : x ∈ C i <;> simp only [hx, indicator_of_mem, indicator_of_notMem,
      not_false_eq_true, sub_self]
  · rw [incomingCurrent_sub, cutoffSource_sub]
    exact isWeakSolution_sub_zeroFlux hU hZ

/-- Corrections for fixed seed and source are unique almost
everywhere. The proof needs only uniqueness of each Neumann
gradient, including on a nonconnected local set. -/
theorem annular_corrections_ae_unique (date : ι → Fin N) (C : ι → Set (Vec d))
    (hC : ∀ i, MeasurableSet (C i))
    (ζ : ι → Vec d → ℝ) (g : Vec d → ℝ) (G : Vec d → Vec d)
    (w v : ι → Vec d → Vec d)
    (hw : ∀ i, ∃ u : H1Function (C i), w i = (C i).indicator u.grad ∧
      IsWeakSolution u (cutoffSource (ζ i) g (incomingCurrent (fun j => (date j).val) ζ G w (date i) N)) 0)
    (hv : ∀ i, ∃ u : H1Function (C i), v i = (C i).indicator u.grad ∧
      IsWeakSolution u (cutoffSource (ζ i) g (incomingCurrent (fun j => (date j).val) ζ G v (date i) N)) 0) :
    ∀ i, w i =ᵐ[volume] v i := by
  classical
  intro i
  generalize hm : N - (date i : ℕ) = m
  induction m using Nat.strong_induction_on generalizing i with
  | h m ih =>
    have hold (j : ι) : j ∈ Finset.univ.filter (fun j => date i < date j) →
        w j =ᵐ[volume] v j := by
      intro hj
      have hj' : (date i : ℕ) < (date j : ℕ) := (Finset.mem_filter.mp hj).2
      have hi := (date i).isLt
      have hjN := (date j).isLt
      exact ih (N - date j) (by omega) j rfl
    have hae : ∀ᵐ x ∂volume, ∀ j ∈ Finset.univ.filter (fun j => date i < date j), w j x = v j x := by
      have he : ∀ᵐ x ∂volume, ∀ j : {j // j ∈ Finset.univ.filter (fun j => date i < date j)}, w j x = v j x :=
        ae_all_iff.mpr fun j => hold j j.property
      exact he.mono fun x hx j hj => hx ⟨j, hj⟩
    have hin : incomingCurrent (fun j => (date j).val) ζ G w (date i) N =ᵐ[volume]
        incomingCurrent (fun j => (date j).val) ζ G v (date i) N := by
      filter_upwards [hae] with x hx
      rw [incomingCurrent_eq_sum_older, incomingCurrent_eq_sum_older]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by rw [hx j hj]
    obtain ⟨u, hu, hU⟩ := hw i
    obtain ⟨z, hz, hZ⟩ := hv i
    have he : cutoffSource (ζ i) g (incomingCurrent (fun j => (date j).val) ζ G w (date i) N)
        =ᵐ[volumeOn (C i)]
        cutoffSource (ζ i) g (incomingCurrent (fun j => (date j).val) ζ G v (date i) N) :=
      (hin.filter_mono ae_restrict_le).mono fun _ hx => by simp only [cutoffSource, hx]
    rw [hu, hz, ← ae_eq_restrict_iff_indicator_ae_eq (hC i)]
    exact (isWeakSolution_congr_zeroFlux he hU).ae_eq_grad hZ

end IsotropicDrift.Foundations.Clearing
