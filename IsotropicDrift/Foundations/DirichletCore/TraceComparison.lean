/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Defs
import IsotropicDrift.Foundations.RoughDrift.Comparison
import IsotropicDrift.Foundations.RoughDrift.Uniqueness
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.H1.Algebra

/-!
# Maximum-principle bounds for changing the trace lift

The paper, Section 15.
-/

public section

open Filter MeasureTheory Set PDE PDE.Ch4Infra

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U : Set (Vec d)}

private theorem sameTrace_sub {u v g G : H1Function U}
    (hu : SameTrace u g) (hv : SameTrace v G) : SameTrace (u - v) (g - G) := by
  obtain ⟨u₀, hu₀, huD⟩ := hu
  obtain ⟨v₀, hv₀, hvD⟩ := hv
  refine ⟨h10Sub u₀ v₀, ?_, ?_⟩
  · filter_upwards [hu₀, hv₀] with x hx hy
    change u.toFun x - v.toFun x - (g.toFun x - G.toFun x) = u₀.toFun x - v₀.toFun x
    rw [← hx, ← hy, sub_sub_sub_comm]
  · filter_upwards [huD, hvD] with x hx hy
    change u.grad x - v.grad x - (g.grad x - G.grad x) = u₀.grad x - v₀.grad x
    rw [← hx, ← hy, sub_sub_sub_comm]

private theorem zero_weakSol (c : Vec d → Mat d) (b : Vec d → Vec d) :
    IsWeakSol U c b 0 0 0 := by
  intro φ
  have h0 (v : Vec d) : vecDot 0 v = 0 := by
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have h1 (v : Vec d) : vecDot v 0 = 0 := vecDot_comm _ _ ▸ h0 v
  have hmul (A : Mat d) : matVecMul A (0 : Vec d) = 0 := Matrix.mulVec_zero _
  simp only [H1Function.zero_grad, Pi.zero_apply, hmul, h0, h1, zero_mul,
    integral_zero, add_zero]
  exact ⟨integrable_zero _ _ _, integrable_zero _ _ _, True.intro⟩

private theorem h10_value_zero (hU : IsOpen U) :
    ∃ v : H10Function U, v.toFun = 0 := by
  refine ⟨H10Function.ofContDiff hU (f := 0) contDiff_const HasCompactSupport.zero ?_, rfl⟩
  rw [tsupport_zero]
  exact empty_subset _

/-- The trace comparison from Section 15. Two solutions of the same
equation with respective lifts g and G differ by at most any essential bound
on the difference of the lifts. The sources and coefficient fields coincide. -/
theorem ae_abs_sub_le_of_same_equation (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {c : Vec d → Mat d} {b : Vec d → Vec d}
    (hc : AEStronglyMeasurable c (volume.restrict U)) {κ M : ℝ} (hκ : 0 < κ)
    (hM : ∀ᵐ x ∂volume.restrict U, ∀ v, vecEuclideanNorm (matVecMul (c x) v) ≤ M * vecEuclideanNorm v)
    (hEll : ∀ᵐ x ∂volume.restrict U, ∀ v, κ * vecNormSq v ≤ vecDot v (matVecMul (c x) v))
    (hb : ∀ i : Fin d, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict U))
    {f : Vec d → ℝ} {F : Vec d → Vec d} {u v g G : H1Function U}
    (hu : IsWeakSol U c b f F u) (hv : IsWeakSol U c b f F v)
    (hug : SameTrace u g) (hvG : SameTrace v G)
    {B : ℝ} (hB : ∀ᵐ x ∂volume.restrict U, |g.toFun x - G.toFun x| ≤ B) :
    ∀ᵐ x ∂volume.restrict U, |u.toFun x - v.toFun x| ≤ B := by
  obtain ⟨o, ho⟩ := h10_value_zero hU
  have htest (w : H1Function U) (hw : ∀ᵐ x ∂volume.restrict U, w.toFun x ≤ B) :
      ∃ t : H10Function U, ∀ᵐ x ∂volume.restrict U, t.toFun x = max (w.toFun x - B) 0 :=
    ⟨o, hw.mono fun x hx => by rw [ho, Pi.zero_apply, max_eq_right (sub_nonpos.mpr hx)]⟩
  have h₁ := weakSol_le hd hU hUb hc hκ hM hEll hb
    (sameTrace_sub hug hvG) (RoughDrift.isWeakSol_sub hu hv) B
    (htest (g - G) (hB.mono fun _ hx => (le_abs_self _).trans hx))
  have h₂ := weakSol_le hd hU hUb hc hκ hM hEll hb
    (sameTrace_sub hvG hug) (RoughDrift.isWeakSol_sub hv hu) B
    (htest (G - g) (hB.mono fun x hx => by
      change G.toFun x - g.toFun x ≤ B
      apply (le_abs_self _).trans
      rwa [abs_sub_comm (G.toFun x) (g.toFun x)]))
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  exact abs_le.mpr ⟨by linarith only [show v.toFun x - u.toFun x ≤ B from hx₂], hx₁⟩

/-- For homogeneous data the pointwise lift bound Γ transfers to the
solution, as used at Section 15 in the exceptional-ball case. -/
theorem ae_abs_le_of_homogeneous (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {c : Vec d → Mat d} {b : Vec d → Vec d}
    (hc : AEStronglyMeasurable c (volume.restrict U)) {κ M : ℝ} (hκ : 0 < κ)
    (hM : ∀ᵐ x ∂volume.restrict U, ∀ v, vecEuclideanNorm (matVecMul (c x) v) ≤ M * vecEuclideanNorm v)
    (hEll : ∀ᵐ x ∂volume.restrict U, ∀ v, κ * vecNormSq v ≤ vecDot v (matVecMul (c x) v))
    (hb : ∀ i : Fin d, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict U))
    {u G : H1Function U} (hu : IsWeakSol U c b 0 0 u) (hG : SameTrace u G)
    {Γ : ℝ} (hΓ : ∀ᵐ x ∂volume.restrict U, |G.toFun x| ≤ Γ) :
    ∀ᵐ x ∂volume.restrict U, |u.toFun x| ≤ Γ := by
  let o := H10Function.ofContDiff hU (f := 0) contDiff_const HasCompactSupport.zero
    (by rw [tsupport_zero]; exact empty_subset _)
  have ho : SameTrace (0 : H1Function U) 0 := by
    refine ⟨o, Filter.Eventually.of_forall fun x => ?_,
      Filter.Eventually.of_forall fun x => ?_⟩
    · rw [sub_self, show o.toH1Function.toFun = 0 from rfl, Pi.zero_apply]
    · rw [sub_self, show o.toH1Function.grad = _ from H10Function.ofContDiff_grad _ _ _ _]
      funext i
      change 0 = fderiv ℝ (fun _ : Vec d => (0 : ℝ)) x (basisVec i)
      simp
  simpa only [H1Function.zero_toFun, Pi.zero_apply, sub_zero] using
    ae_abs_sub_le_of_same_equation hd hU hUb hc hκ hM hEll hb hu (zero_weakSol c b) hG ho
      (by simpa only [H1Function.zero_toFun, Pi.zero_apply, sub_zero] using hΓ)

end IsotropicDrift.Foundations.DirichletCore
