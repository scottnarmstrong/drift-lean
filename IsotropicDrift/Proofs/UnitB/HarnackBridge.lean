/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.PDE.AffineChange

/-!
# From representative-level solutions to the hypotheses of `t.harnack`

A positive weak solution `v ∈ H¹(U)` of `-div (aᵀ ∇v + v b) = 0` gives the local Sobolev and
integral hypotheses of `IsotropicDrift.Construction.harnack`.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem harnack_vecDot_add_left' (x y z : Vec d) : vecDot (x + y) z = vecDot x z + vecDot y z := by
  simp [vecDot, add_mul, Finset.sum_add_distrib]

/-- `H¹(U)` functions are locally `L²` with their chosen gradient. -/
theorem harnack_isW1pLocOn_of_h1 {U : Set (Vec d)} (v : H1Function U) :
    IsW1pLocOn U 2 v.toFun v.grad := by
  refine ⟨v.hasWeakGradient, fun K _ hKU => ⟨?_, fun i => ?_⟩⟩
  · exact v.memL2.mono_measure (Measure.restrict_mono_set volume hKU)
  · exact (v.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hKU)

/-- The integral form of the equation in `t.harnack`. -/
theorem harnack_flux_of_solution {U : Set (Vec d)} {a : CoeffField d} {b : Vec d → Vec d}
    {v : H1Function U}
    (hv : IsWeakDivergenceFormSolutionOn (fun w => (a w).transpose) U v 0
      (fun w => v w • b w)) (φ : WeakTestFunction U) :
    IntegrableOn (fun x => vecDot
        (matVecMul (a x).transpose (v.grad x) + v x • b x)
        (fun i => φ.partialDeriv i x)) U ∧
      ∫ x in U, vecDot (matVecMul (a x).transpose (v.grad x) + v x • b x)
        (fun i => φ.partialDeriv i x) = 0 := by
  obtain ⟨⟨hf, -, hF⟩, he⟩ := hv φ
  have hsplit : (fun x => vecDot (matVecMul (a x).transpose (v.grad x) + v x • b x)
        (fun i => φ.partialDeriv i x)) =
      fun x => vecDot (matVecMul (a x).transpose (v.grad x)) (φ.grad x) +
        vecDot (v x • b x) (φ.grad x) := funext fun x => harnack_vecDot_add_left' _ _ _
  rw [hsplit]
  refine ⟨hf.add hF, ?_⟩
  rw [integral_add hf hF, he]
  simp

/-- Translating a solution: the local Sobolev hypothesis on the translated domain. -/
theorem harnack_isW1pLocOn_translate {V : Set (Vec d)} (v : H1Function V) (z : Vec d)
    {U : Set (Vec d)} (hU : U = translateSet z V) :
    IsW1pLocOn U 2 (fun w => v (w - z)) (fun w => v.grad (w - z)) := by
  subst hU
  exact harnack_isW1pLocOn_of_h1 (v.translate z)

/-- Translating a solution: the integral equation on the translated domain. -/
theorem harnack_flux_translate {V : Set (Vec d)} {a : CoeffField d} {b : Vec d → Vec d}
    {v : H1Function V}
    (hv : IsWeakDivergenceFormSolutionOn (fun w => (a w).transpose) V v 0
      (fun w => v w • b w)) (z : Vec d) {U : Set (Vec d)} (hU : U = translateSet z V)
    (φ : WeakTestFunction U) :
    IntegrableOn (fun w => vecDot
        (matVecMul (a (w - z)).transpose (v.grad (w - z)) + v (w - z) • b (w - z))
        (fun i => φ.partialDeriv i w)) U ∧
      ∫ w in U, vecDot (matVecMul (a (w - z)).transpose (v.grad (w - z)) + v (w - z) • b (w - z))
        (fun i => φ.partialDeriv i w) = 0 := by
  subst hU
  exact harnack_flux_of_solution (a := fun w => a (w - z)) (b := fun w => b (w - z))
    (v := v.translate z) (hv.translate z) φ

end IsotropicDrift.Construction

end
