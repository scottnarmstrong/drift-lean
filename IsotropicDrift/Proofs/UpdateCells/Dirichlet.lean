/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughDrift.Comparison
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import IsotropicDrift.Foundations.ConstitutiveCore.CutFill
import IsotropicDrift.Proofs.UpdateSolve.Unique
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.Ch4.H10Algebra

/-!
# The homogeneous Dirichlet problem with an `H¹` datum

Existence, uniqueness and the weak maximum principle for `-∇·(A ∇u) = 0`, `u - g ∈ H¹₀(U)`,
in the relational form `IsDirichletSolution` of the construction (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open IsotropicDrift.Foundations IsotropicDrift.Foundations.RoughDrift IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCells

variable {d : ℕ} {U : Set (Vec d)} {A : Vec d → Mat d} {μ M : ℝ}

/-- The datum of a solution as an `H¹` function. -/
theorem exists_h1_datum_of_isDirichletSolution {F : Vec d → Vec d} {s g : Vec d → ℝ}
    {Dg : Vec d → Vec d} {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsDirichletSolution U A F s g Dg u Du) :
    ∃ G V : H1Function U, G.toFun = g ∧ G.grad = Dg ∧ V.toFun = u ∧ V.grad = Du := by
  obtain ⟨hg, hDg, hwg, hu, hDu, hwu, -⟩ := h
  exact ⟨⟨g, Dg, hg, hDg, hwg⟩, ⟨u, Du, hu, hDu, hwu⟩, rfl, rfl, rfl, rfl⟩

private theorem vecDot_add_zero (a b : Vec d) :
    vecDot (a + 0) b = vecDot a b := by rw [add_zero]

private theorem matVecMul_add' (B : Mat d) (v w : Vec d) :
    matVecMul B (v + w) = matVecMul B v + matVecMul B w := by
  change B.mulVec (v + w) = B.mulVec v + B.mulVec w
  rw [Matrix.mulVec_add]

/-- Existence of the solution with an `H¹` datum `g` (Lax–Milgram). -/
theorem exists_isDirichletSolution_datum (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hμ : 0 < μ) (hA : IsBoundedCoercive A U μ M)
    (g : H1Function U) :
    ∃ u Du, IsDirichletSolution U A (fun _ => 0) (fun _ => 0) g.toFun g.grad u Du := by
  have hF : MemVectorL2On U (fun x => matVecMul (A x) (g.grad x)) :=
    hA.memVectorL2On_matVecMul g.gradMemL2
  obtain ⟨z, Dz, hz⟩ := exists_isDirichletSolution_zero hd hU hUB hμ hA hF
  obtain ⟨-, Z, -, -, hZf, hZg⟩ := exists_h1_datum_of_isDirichletSolution hz
  obtain ⟨-, -, -, -, -, -, h10, heq⟩ := hz
  let W : H1Function U := g + Z
  have hWf : W.toFun = fun x => g.toFun x + z x := by
    funext x
    simp only [W, H1Function.add_toFun, hZf]
  have hWg : W.grad = fun x => g.grad x + Dz x := by
    funext x
    simp only [W, H1Function.add_grad, hZg]
  refine ⟨W.toFun, W.grad, g.memL2, g.gradMemL2, g.hasWeakGradient, W.memL2, W.gradMemL2,
    W.hasWeakGradient, ?_, fun ψ => ?_⟩
  · have e1 : (fun x => W.toFun x - g.toFun x) = fun x => z x - 0 := by
      funext x
      rw [hWf]
      ring
    have e2 : (fun x => W.grad x - g.grad x) = fun x => Dz x - 0 := by
      funext x
      rw [hWg]
      change g.grad x + Dz x - g.grad x = Dz x - 0
      rw [sub_zero, add_sub_cancel_left]
    rw [e1, e2]
    exact h10
  · have e : (fun x => vecDot (matVecMul (A x) (W.grad x) + (0 : Vec d)) (ψ.toH1Function.grad x)) =
        fun x => vecDot (matVecMul (A x) (Dz x) + matVecMul (A x) (g.grad x))
          (ψ.toH1Function.grad x) := by
      funext x
      rw [add_zero, hWg, matVecMul_add', add_comm]
    refine ⟨?_, (heq ψ).2.1, ?_⟩
    · exact e ▸ (heq ψ).1
    · exact (congrArg (fun f => ∫ x in U, f x) e).trans (heq ψ).2.2

/-- The difference of a solution and its datum solves the zero-datum problem. -/
private theorem isDirichletSolution_sub_datum {g : H1Function U} {u : Vec d → ℝ}
    {Du : Vec d → Vec d}
    (h : IsDirichletSolution U A (fun _ => 0) (fun _ => 0) g.toFun g.grad u Du) :
    IsDirichletSolution U A (fun x => matVecMul (A x) (g.grad x)) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun x => u x - g.toFun x) (fun x => Du x - g.grad x) := by
  obtain ⟨-, V, -, -, hVf, hVg⟩ := exists_h1_datum_of_isDirichletSolution h
  obtain ⟨-, -, -, -, -, -, h10, heq⟩ := h
  let Z : H1Function U := V - g
  have hZf : Z.toFun = fun x => u x - g.toFun x := by
    funext x
    simp only [Z, H1Function.sub_toFun, hVf]
  have hZg : Z.grad = fun x => Du x - g.grad x := by
    funext x
    simp only [Z, H1Function.sub_grad, hVg]
  refine ⟨MemLp.zero, fun _ => MemLp.zero, (0 : H1Function U).hasWeakGradient, ?_, ?_, ?_, ?_,
    fun ψ => ?_⟩
  · exact hZf ▸ Z.memL2
  · exact hZg ▸ Z.gradMemL2
  · exact hZf ▸ hZg ▸ Z.hasWeakGradient
  · simpa only [sub_zero] using h10
  · have e : (fun x => vecDot (matVecMul (A x) (Du x - g.grad x) + matVecMul (A x) (g.grad x))
        (ψ.toH1Function.grad x)) =
        fun x => vecDot (matVecMul (A x) (Du x) + 0) (ψ.toH1Function.grad x) := by
      funext x
      rw [add_zero, ← matVecMul_add', sub_add_cancel]
    refine ⟨e ▸ (heq ψ).1, (heq ψ).2.1, ?_⟩
    exact (congrArg (fun f => ∫ x in U, f x) e).trans (heq ψ).2.2

/-- Uniqueness almost everywhere of the solution and its gradient. -/
theorem isDirichletSolution_datum_unique (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hμ : 0 < μ) (hA : IsBoundedCoercive A U μ M)
    (hAm : AEStronglyMeasurable A (volume.restrict U))
    {g : Vec d → ℝ} {Dg Dg' : Vec d → Vec d} {u u' : Vec d → ℝ} {Du Du' : Vec d → Vec d}
    (h : IsDirichletSolution U A (fun _ => 0) (fun _ => 0) g Dg u Du)
    (h' : IsDirichletSolution U A (fun _ => 0) (fun _ => 0) g Dg' u' Du') :
    u =ᵐ[volume.restrict U] u' ∧ Du =ᵐ[volume.restrict U] Du' := by
  obtain ⟨G, -, hGf, hGg, -⟩ := exists_h1_datum_of_isDirichletSolution h
  obtain ⟨G', -, hGf', hGg', -⟩ := exists_h1_datum_of_isDirichletSolution h'
  have hDG : G.grad =ᵐ[volume.restrict U] G'.grad :=
    grad_ae_eq_of_ae_eq hU G G' (by rw [hGf, hGf'])
  rw [← hGf, ← hGg] at h
  have h'' : IsDirichletSolution U A (fun _ => 0) (fun _ => 0) G.toFun G.grad u' Du' := by
    obtain ⟨-, -, -, hu, hDu, hwu, h10, heq⟩ := h'
    refine ⟨G.memL2, G.gradMemL2, G.hasWeakGradient, hu, hDu, hwu, ?_, heq⟩
    obtain ⟨v, hv, hf, hg'⟩ := h10
    refine ⟨v, hv, ?_, ?_⟩
    · rw [hGf]
      exact hf
    · refine hg'.trans ?_
      filter_upwards [hDG] with x hx
      rw [hx, hGg']
  have hz := isDirichletSolution_sub_datum h
  have hz' := isDirichletSolution_sub_datum h''
  have hF : MemVectorL2On U (fun x => matVecMul (A x) (G.grad x)) :=
    hA.memVectorL2On_matVecMul G.gradMemL2
  obtain ⟨hf, hgrad⟩ := isDirichletSolution_zero_unique hd hU hUB hμ hA hAm hF hz hz'
  constructor
  · filter_upwards [hf] with x hx
    exact sub_left_inj.mp hx
  · filter_upwards [hgrad] with x hx
    exact sub_left_inj.mp hx

/-- **Weak maximum principle**: if the boundary datum is at most `t`, so is the solution. -/
theorem isDirichletSolution_le (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    (hμ : 0 < μ) (hA : IsBoundedCoercive A U μ M)
    (hAm : AEStronglyMeasurable A (volume.restrict U)) {g : Vec d → ℝ} {Dg : Vec d → Vec d}
    {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsDirichletSolution U A (fun _ => 0) (fun _ => 0) g Dg u Du) (t : ℝ)
    (hgt : ∀ᵐ x ∂volume.restrict U, g x ≤ t) :
    ∀ᵐ x ∂volume.restrict U, u x ≤ t := by
  obtain ⟨G, V, hGf, hGg, hVf, hVg⟩ := exists_h1_datum_of_isDirichletSolution h
  obtain ⟨-, -, -, -, -, -, h10, heq⟩ := h
  obtain ⟨v, hv, hvg⟩ := Foundations.ConstitutiveCore.exists_h10_of_isW10pIn h10
  have htrace : SameTrace V G := by
    refine ⟨v, ?_, ?_⟩
    · filter_upwards [hv] with x hx
      rw [hVf, hGf, hx]
    · filter_upwards [hvg] with x hx
      rw [hVg, hGg, hx]
  have hweak : IsWeakSol U A (fun _ => 0) 0 0 V := by
    intro φ
    have h0 (r : Vec d) : vecDot 0 r = 0 := by
      simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    have he : (fun x => vecDot (matVecMul (A x) (Du x) + 0) (φ.toH1Function.grad x)) =
        fun x => vecDot (matVecMul (A x) (V.grad x)) (φ.toH1Function.grad x) := by
      funext x
      rw [add_zero, hVg]
    refine ⟨he ▸ (heq φ).1, ?_, ?_⟩
    · simp only [h0, zero_mul]
      exact integrable_zero _ _ _
    · simp only [h0, zero_mul, Pi.zero_apply, integral_zero, add_zero]
      have h1 := (heq φ).2.2
      rw [he] at h1
      simpa only [zero_mul, integral_zero] using h1
  have hw : ∃ w : H10Function U,
      ∀ᵐ x ∂volume.restrict U, w.toH1Function.toFun x = max (G.toFun x - t) 0 := by
    refine ⟨PDE.Ch4Infra.h10Sub v v, ?_⟩
    filter_upwards [hgt] with x hx
    rw [hGf, max_eq_right (sub_nonpos.mpr hx)]
    exact sub_self _
  have hle := weakSol_le (e := fun _ => 0) hd hU hUB hAm hμ hA.bound hA.coercive
    (fun _ => MemLp.zero) htrace hweak t hw
  rwa [hVf] at hle

end IsotropicDrift.UpdateCells

end
