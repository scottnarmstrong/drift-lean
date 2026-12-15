/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.WeakDivergenceForm
import PDEFoundation.Sobolev.H1.MeanEnergyOperator
import Mathlib.Tactic.Linarith

/-!
# From `C_c^∞` tests to `H¹₀(V)` tests (Section 14)

The equation `∇·(aᵀ∇v + vD) = 0` of `e.mom.veq` is printed (and proved, `ratio_weak_equation`)
against smooth compactly supported tests. The truncation lemma of Step 4 is stated for the weak
solutions tested on `H¹₀(V)` (`IsWeakDivergenceFormH10SolutionOn`). The two agree when the coefficient
is bounded on `V` and the flux and the forcing are in `L²(V)`: this is density of `C_c^∞(V)` in
`H¹₀(V)`, in the form `IsWeakDivergenceFormL2SolutionOn.toH10SolutionOn`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem momGlue_vecDot_add_left (x y z : Vec d) :
    vecDot (x + y) z = vecDot x z + vecDot y z := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- **The adapter.** Let `V` be open and `a` a matrix field with measurable entries and the
almost-everywhere operator bound `|aξ| ≤ B|ξ|` on `V`; let `u ∈ H¹(V)` and `F ∈ L²(V)`. If
`∫_V (a∇u + F)·∇φ = 0` for every `φ ∈ C_c^∞(V)`, then `u` is a weak solution of
`-∇·(a∇u) = ∇·F` tested against all of `H¹₀(V)`. -/
theorem momGlue_h10_of_smooth_tested {V : Set (Vec d)} {a : Vec d → Mat d}
    {u : H1Function V} {F : Vec d → Vec d} (hF : MemVectorL2On V F)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun x => a x i j) (volume.restrict V))
    {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ᵐ x ∂(volume.restrict V), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x) ξ) ≤ B * vecEuclideanNorm ξ)
    (hid : ∀ φ : WeakTestFunction V,
      ∫ x in V, vecDot (matVecMul (a x) (u.grad x) + F x) (φ.grad x) = 0) :
    IsWeakDivergenceFormH10SolutionOn a V u 0 F := by
  have hflux : MemVectorL2On V (fun x => matVecMul (a x) (u.grad x)) :=
    memVectorL2On_matVecMul_of_ae_operator_bound u.gradMemL2 hmeas hB hbd
  have hzero : MemL2On V (0 : Vec d → ℝ) := MemLp.zero
  have hsol : IsWeakDivergenceFormL2SolutionOn a V u 0 F :=
    { flux_memL2 := hflux
      source_memL2 := hzero
      forcing_memL2 := hF
      identity := fun φ => by
        have h1 := integrableOn_vecDot_weakTestFunction_grad hflux φ
        have h2 := integrableOn_vecDot_weakTestFunction_grad hF φ
        have h3 := hid φ
        simp only [momGlue_vecDot_add_left] at h3
        rw [integral_add h1 h2] at h3
        simp only [Pi.zero_apply, zero_mul, integral_zero]
        linarith only [h3] }
  exact hsol.toH10SolutionOn

/-- Tests supported in `V ⊆ Q` are tests on `Q`: an identity on `Q` restricts to `V`. -/
theorem momGlue_test_restrict {V Q : Set (Vec d)} (hVQ : V ⊆ Q) (hQm : MeasurableSet Q)
    {G : Vec d → Vec d}
    (h : ∀ φ : WeakTestFunction Q, ∫ x in Q, vecDot (G x) (fun i => φ.partialDeriv i x) = 0) :
    ∀ φ : WeakTestFunction V, ∫ x in V, vecDot (G x) (φ.grad x) = 0 := by
  intro φ
  let ψ : WeakTestFunction Q :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hVQ⟩
  have h1 := h ψ
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQm hVQ] at h1
  · exact h1
  intro x hx
  have h0 : ∀ i, ψ.partialDeriv i x = 0 := fun i =>
    image_eq_zero_of_notMem_tsupport (fun hx' =>
      hx.2 (φ.tsupport_subset (tsupport_fderiv_apply_subset ℝ (basisVec i) hx')))
  simp only [vecDot, h0, mul_zero, Finset.sum_const_zero]

end IsotropicDrift.Construction

end
