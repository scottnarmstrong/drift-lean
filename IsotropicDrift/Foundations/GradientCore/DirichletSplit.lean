/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.RoughDrift.WellPosed
import IsotropicDrift.Foundations.RoughDrift.Uniqueness
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# Removing the source on a smaller open set

The local homogeneous comparison starts by splitting the solution into a
homogeneous solution and a zero-boundary Dirichlet correction on the
comparison domain.
-/

public section

open PDE MeasureTheory Set

namespace IsotropicDrift.Foundations.GradientCore

open Construction RoughDrift

variable {d : ℕ}

private theorem vecDot_add (v w ξ : Vec d) :
    vecDot (v + w) ξ = vecDot v ξ + vecDot w ξ := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem vecDot_neg (v ξ : Vec d) :
    vecDot (-v) ξ = -vecDot v ξ := by
  simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem vecDot_sub (v w ξ : Vec d) :
    vecDot (v - w) ξ = vecDot v ξ - vecDot w ξ := by
  rw [sub_eq_add_neg, vecDot_add, vecDot_neg, sub_eq_add_neg]

private theorem vecDot_zero_right (v : Vec d) : vecDot v 0 = 0 := by
  simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private theorem vecDot_zero_left (v : Vec d) : vecDot 0 v = 0 :=
  (vecDot_comm 0 v).trans (vecDot_zero_right v)

private theorem weak_flux_restrict {U V : Set (Vec d)} (hU : IsOpen U)
    (hV : IsOpen V) (hVU : V ⊆ U) {J : Vec d → Vec d}
    (hJ : ∀ φ : H10Function U, ∫ x in U, vecDot (J x) (φ.grad x) = 0)
    (φ : H10Function V) : ∫ x in V, vecDot (J x) (φ.grad x) = 0 := by
  have he := hJ (φ.zeroExtend hU hV hVU)
  rw [H10Function.zeroExtend_grad] at he
  have hpoint (x : Vec d) : vecDot (J x) (V.indicator φ.grad x) =
      V.indicator (fun y => vecDot (J y) (φ.grad y)) x := by
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, vecDot_zero_right]
  simp only [hpoint] at he
  rwa [integral_indicator hV.measurableSet, Measure.restrict_restrict_of_subset hVU] at he

/-- The Dirichlet splitting of Section 8, with
`V = B^♯`. The correction solves the original divergence equation
with zero trace in `V`; the remainder solves the homogeneous equation there. -/
theorem exists_dirichlet_split (hd : 3 ≤ d) {U V K : Set (Vec d)}
    (hU : IsOpen U) (hV : IsOpen V) (hVB : Bornology.IsBounded V) (hVU : V ⊆ U)
    {cEff : ℝ} {a : Vec d → Mat d} {F : Vec d → Vec d}
    (ha : IsNearIdentityOff cEff V K a) (hF : VecMemLp 2 V F)
    (u : H1Function U) (hsol : ∀ φ : H10Function U,
      ∫ x in U, vecDot (matVecMul (a x) (u.grad x) + F x) (φ.grad x) = 0) :
    ∃ (h : H1Function V) (w : H10Function V),
      (∀ x, u.grad x = h.grad x + w.grad x) ∧
      (∀ φ : H10Function V,
        ∫ x in V, vecDot (matVecMul (a x) (w.grad x) + F x) (φ.grad x) = 0) ∧
      ∀ φ : H10Function V,
        ∫ x in V, vecDot (matVecMul (a x) (h.grad x)) (φ.grad x) = 0 := by
  obtain ⟨ham, ⟨M, hM⟩, ⟨c, hc, hell⟩, _⟩ := ha
  have hell' := hell.mono fun x hx ξ => (hx ξ).trans_eq
    (Truncation.vecDot_matVecMul_symmPart _ _)
  have hA := isBoundedCoercive_of ham hM hell'
  have hFn : VecMemLp 2 V (fun x => -F x) := fun i => (hF i).neg
  obtain ⟨w', hwtrace, hw'⟩ := (existsUnique_weakSol hd hV hVB ham hc hM hell'
    (e := 0) (fun _ => MemLp.zero) (f := 0) MemLp.zero hFn 0).1
  obtain ⟨w, _, hweq⟩ := hwtrace
  simp only [H1Function.zero_grad, Pi.zero_apply, sub_zero] at hweq
  let uV := u.restrict hV hVU
  let h := uV - w.toH1Function
  have huV : ∀ x, uV.grad x = u.grad x := fun _ => rfl
  have hgrad : ∀ x, h.grad x = u.grad x - w.grad x := fun _ => rfl
  have hw (φ : H10Function V) :
      ∫ x in V, vecDot (matVecMul (a x) (w.grad x) + F x) (φ.grad x) = 0 := by
    have hwtest := (hw' φ).2.2
    simp only [Pi.zero_apply, vecDot_zero_left, zero_mul, integral_zero, add_zero,
      zero_add, vecDot_neg, integral_neg] at hwtest
    have hreplace : (∫ x in V, vecDot (matVecMul (a x) (w.grad x)) (φ.grad x)) =
        ∫ x in V, vecDot (matVecMul (a x) (w'.grad x)) (φ.grad x) := by
      apply integral_congr_ae
      filter_upwards [hweq] with x hx
      rw [hx]
    simp only [vecDot_add]
    rw [integral_add (integrableOn_flux hA w.toH1Function φ)
      (integrableOn_vecDot_of_memVectorL2On hF φ.toH1Function.gradMemL2), hreplace, hwtest,
      neg_add_cancel]
  refine ⟨h, w, fun x => (sub_add_cancel (u.grad x) (w.grad x)).symm, hw, ?_⟩
  intro φ
  have hu := weak_flux_restrict hU hV hVU hsol φ
  simp only [vecDot_add] at hu
  change (∫ x in V, vecDot (matVecMul (a x) (uV.grad x)) (φ.grad x) +
    vecDot (F x) (φ.grad x)) = 0 at hu
  rw [integral_add (integrableOn_flux hA uV φ)
    (integrableOn_vecDot_of_memVectorL2On hF φ.toH1Function.gradMemL2)] at hu
  have hwφ := hw φ
  simp only [vecDot_add] at hwφ
  rw [integral_add (integrableOn_flux hA w.toH1Function φ)
    (integrableOn_vecDot_of_memVectorL2On hF φ.toH1Function.gradMemL2)] at hwφ
  have hsplit (x : Vec d) :
      vecDot (matVecMul (a x) (h.grad x)) (φ.grad x) =
        vecDot (matVecMul (a x) (uV.grad x)) (φ.grad x) -
          vecDot (matVecMul (a x) (w.grad x)) (φ.grad x) := by
    rw [hgrad, ← huV x]
    change vecDot ((a x).mulVec (uV.grad x - w.grad x)) (φ.grad x) = _
    rw [Matrix.mulVec_sub, vecDot_sub]
    rfl
  simp only [hsplit]
  rw [integral_sub (integrableOn_flux hA uV φ) (integrableOn_flux hA w.toH1Function φ)]
  linarith only [hu, hwφ]

end IsotropicDrift.Foundations.GradientCore

end
