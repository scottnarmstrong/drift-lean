/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import PDEFoundation.Analysis.Newtonian.Matrix.ChangeLinear

/-!
# The weak-form algebra of Step 5 (Section 11)

Testing the equation of `Ψ` with `φ*` and the trial equation with `Ψ`:
`∫ Ṽ·𝐪* = ∫ a φ* + ∫ f·(Ṽ + ∇Ψ)` for `𝐪* = f + Aᵗ∇φ*`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem testpair_integrableOn_congr {U : Set (Vec d)} {f g : Vec d → ℝ}
    (h : IntegrableOn f U) (hfg : f =ᵐ[volume.restrict U] g) : IntegrableOn g U :=
  h.congr_fun_ae hfg

/-- A zero-data Dirichlet solution (with any source) has an `H¹₀` representative. -/
theorem testPair_h10_rep {U : Set (Vec d)} {A : Vec d → Mat d} {F : Vec d → Vec d}
    {s : Vec d → ℝ} {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsDirichletSolution U A F s (fun _ => 0) (fun _ => 0) u Du) :
    ∃ w : H10Function U, w.toFun =ᵐ[volume.restrict U] u ∧
      w.grad =ᵐ[volume.restrict U] Du := by
  obtain ⟨q, ⟨happrox⟩, hq1, hq2⟩ := h.2.2.2.2.2.2.1
  exact ⟨q.toH1Function.toH10Function happrox, hq1.trans (ae_of_all _ fun x => sub_zero _),
    hq2.trans (ae_of_all _ fun x => sub_zero _)⟩

/-- The weak-form identity of Step 5: for a trial `φ*` solving the trial equation with
coefficient `Aᵗ` and datum `f`, and `Ψ` solving `-∇·A(Ṽ + ∇Ψ) = a`,
`∫ Ṽ·(f + Aᵗ∇φ*) = ∫ a φ* + ∫ f·(Ṽ + ∇Ψ)`. -/
theorem testPair_weak_identity {U : Set (Vec d)} {A : Vec d → Mat d}
    {f Vt : Vec d → Vec d} {a : Vec d → ℝ} {φ Ψ : Vec d → ℝ} {Dφ DΨ : Vec d → Vec d}
    (hφ : IsDirichletSolution U (fun x => (A x).transpose) f (fun _ => 0) (fun _ => 0)
      (fun _ => 0) φ Dφ)
    (hΨ : IsDirichletSolution U A (fun x => matVecMul (A x) (Vt x)) a (fun _ => 0)
      (fun _ => 0) Ψ DΨ)
    (hfΨ : IntegrableOn (fun x => vecDot (f x) (DΨ x)) U)
    (hfV : IntegrableOn (fun x => vecDot (f x) (Vt x)) U) :
    IntegrableOn (fun x => vecDot (Vt x) (f x + matVecMul (A x).transpose (Dφ x))) U ∧
    ∫ x in U, vecDot (Vt x) (f x + matVecMul (A x).transpose (Dφ x)) =
      (∫ x in U, a x * φ x) + ∫ x in U, vecDot (f x) (Vt x + DΨ x) := by
  obtain ⟨wφ, hwφ, hgφ⟩ := testPair_h10_rep hφ
  obtain ⟨wΨ, hwΨ, hgΨ⟩ := testPair_h10_rep hΨ
  -- the equation of `Ψ` tested with `wφ`, the trial equation tested with `wΨ`
  obtain ⟨hI1, -, hE1⟩ := hΨ.2.2.2.2.2.2.2 wφ
  obtain ⟨hI2, -, hE2⟩ := hφ.2.2.2.2.2.2.2 wΨ
  -- integrands with the gradients of the representatives replaced
  set I1 : Vec d → ℝ := fun x => vecDot (matVecMul (A x) (DΨ x) + matVecMul (A x) (Vt x)) (Dφ x)
    with hI1def
  set I2 : Vec d → ℝ := fun x => vecDot (matVecMul (A x).transpose (Dφ x) + f x) (DΨ x)
    with hI2def
  have hI1' : IntegrableOn I1 U := by
    refine testpair_integrableOn_congr hI1 ?_
    filter_upwards [hgφ] with x hx
    simp only [hI1def, hx]
  have hI2' : IntegrableOn I2 U := by
    refine testpair_integrableOn_congr hI2 ?_
    filter_upwards [hgΨ] with x hx
    simp only [hI2def, hx]
  have hE1' : (∫ x in U, I1 x) = ∫ x in U, a x * φ x := by
    have hl : (∫ x in U, I1 x) = ∫ x in U, vecDot (matVecMul (A x) (DΨ x) +
        matVecMul (A x) (Vt x)) (wφ.grad x) := by
      refine integral_congr_ae ?_
      filter_upwards [hgφ] with x hx
      simp only [hI1def, hx]
    have hr : (∫ x in U, a x * wφ.toFun x) = ∫ x in U, a x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hwφ] with x hx
      rw [hx]
    rw [hl, ← hr]
    exact hE1
  have hE2' : (∫ x in U, I2 x) = 0 := by
    have h0 : (∫ x in U, (0 : ℝ) * wΨ.toFun x) = 0 := by simp
    rw [h0] at hE2
    rw [← hE2]
    refine integral_congr_ae ?_
    filter_upwards [hgΨ] with x hx
    simp only [hI2def, hx]
  -- the pointwise decomposition
  have hdec : ∀ x, vecDot (Vt x) (f x + matVecMul (A x).transpose (Dφ x)) =
      vecDot (f x) (Vt x) + (I1 x - I2 x + vecDot (f x) (DΨ x)) := by
    intro x
    simp only [hI1def, hI2def]
    have e1 := MatChange.vecDot_matVecMul_left (A x) (DΨ x) (Dφ x)
    have e2 := MatChange.vecDot_matVecMul_left (A x) (Vt x) (Dφ x)
    have c1 := vecDot_comm (Vt x) (f x + matVecMul (A x).transpose (Dφ x))
    have c2 := vecDot_comm (DΨ x) (matVecMul (A x).transpose (Dφ x))
    have c3 := vecDot_comm (Vt x) (matVecMul (A x).transpose (Dφ x))
    simp only [MatChange.vecDot_eq_dotProduct, add_dotProduct, dotProduct_add] at e1 e2 c1 c2 c3 ⊢
    linarith only [e1, e2, c1, c2, c3]
  have hsum : IntegrableOn (fun x => vecDot (f x) (Vt x) + (I1 x - I2 x + vecDot (f x) (DΨ x))) U :=
    hfV.add ((hI1'.sub hI2').add hfΨ)
  have hint : IntegrableOn (fun x => vecDot (Vt x) (f x + matVecMul (A x).transpose (Dφ x))) U := by
    simpa only [← hdec] using hsum
  refine ⟨hint, ?_⟩
  have hfull : (fun x => vecDot (f x) (Vt x + DΨ x)) =
      fun x => vecDot (f x) (Vt x) + vecDot (f x) (DΨ x) := by
    funext x
    simp only [MatChange.vecDot_eq_dotProduct, dotProduct_add]
  simp only [hdec]
  have hsplit : (∫ x in U, (vecDot (f x) (Vt x) + (I1 x - I2 x + vecDot (f x) (DΨ x)))) =
      (∫ x in U, vecDot (f x) (Vt x)) + ((∫ x in U, I1 x) - (∫ x in U, I2 x) +
        ∫ x in U, vecDot (f x) (DΨ x)) := by
    have hA : IntegrableOn (fun x => I1 x - I2 x) U := hI1'.sub hI2'
    have hB : IntegrableOn (fun x => I1 x - I2 x + vecDot (f x) (DΨ x)) U := hA.add hfΨ
    rw [integral_add hfV hB, integral_add hA hfΨ, integral_sub hI1' hI2']
  rw [hsplit, hE1', hE2', hfull, integral_add hfV hfΨ]
  ring

end IsotropicDrift.Construction

end
