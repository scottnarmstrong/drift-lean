/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Sobolev.Ch4.H10Algebra

/-!
# Finite linear combinations of solutions of the homogeneous Dirichlet problem

If `u_j` solves `-∇·(A ∇u_j) = 0` with `u_j - g_j ∈ H¹₀(U)`, then `∑ c_j u_j` solves the same
problem with datum any function equal to `∑ c_j g_j` almost everywhere.
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCells

variable {d : ℕ} {U : Set (Vec d)} {ι : Type*}

private theorem exists_h1_sum (c : ι → ℝ) (u : ι → H1Function U) (s : Finset ι) :
    ∃ v : H1Function U, v.toFun = (fun x => ∑ j ∈ s, c j * u j x) ∧
      v.grad = fun x => ∑ j ∈ s, c j • (u j).grad x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_, ?_⟩
      · funext x
        rw [Finset.sum_empty]
        rfl
      · funext x
        rw [Finset.sum_empty]
        rfl
  | insert j s hj ih =>
      obtain ⟨v, hv, hg⟩ := ih
      refine ⟨c j • u j + v, ?_, ?_⟩
      · funext x
        rw [Finset.sum_insert hj, H1Function.add_toFun, H1Function.smul_toFun, hv]
      · funext x
        rw [Finset.sum_insert hj, H1Function.add_grad, H1Function.smul_grad, hg]

private theorem exists_h10_add (a b : H10Function U) :
    ∃ v : H10Function U, (v.toH1Function.toFun = fun x => a x + b x) ∧
      v.toH1Function.grad = fun x => a.toH1Function.grad x + b.toH1Function.grad x := by
  refine ⟨h10Sub a (h10Sub (h10Sub b b) b), ?_, ?_⟩
  · funext x
    change a.toH1Function.toFun x - ((b.toH1Function.toFun x - b.toH1Function.toFun x) -
      b.toH1Function.toFun x) = a.toH1Function.toFun x + b.toH1Function.toFun x
    ring
  · funext x
    change a.toH1Function.grad x - ((b.toH1Function.grad x - b.toH1Function.grad x) -
      b.toH1Function.grad x) = a.toH1Function.grad x + b.toH1Function.grad x
    abel

private theorem exists_h10_const_mul (hU : IsOpen U) (c : ℝ) (a : H10Function U) :
    ∃ v : H10Function U, (v.toH1Function.toFun = fun x => c * a x) ∧
      v.toH1Function.grad = fun x => c • a.toH1Function.grad x := by
  have hη : EucLip 0 (fun _ : Vec d => c) := fun x y => by
    simp only [sub_self, abs_zero, zero_mul, le_refl]
  refine ⟨mulLipOfH10 hU a hη le_rfl (M := |c|) (fun _ => le_rfl), rfl, ?_⟩
  funext x
  change c • a.toH1Function.grad x + a.toH1Function.toFun x •
    classicalGradient (fun _ : Vec d => c) x = c • a.toH1Function.grad x
  have h0 : classicalGradient (fun _ : Vec d => c) x = 0 := by
    funext i
    rw [classicalGradient_apply, fderiv_const_apply]
    rfl
  rw [h0, smul_zero, add_zero]

private theorem exists_h10_sum (hU : IsOpen U) (c : ι → ℝ) (u : ι → H10Function U)
    (s : Finset ι) :
    ∃ v : H10Function U, (v.toH1Function.toFun = fun x => ∑ j ∈ s, c j * u j x) ∧
      v.toH1Function.grad = fun x => ∑ j ∈ s, c j • (u j).toH1Function.grad x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rcases isEmpty_or_nonempty ι with h | ⟨⟨j⟩⟩
      · obtain ⟨v, hv, hg⟩ := exists_h10_const_mul hU 0
          (H10Function.ofContDiff hU (contDiff_const (c := (0 : ℝ))) HasCompactSupport.zero
            (by simp [tsupport, Function.support]))
        refine ⟨v, ?_, ?_⟩
        · rw [hv]
          funext x
          simp
        · rw [hg]
          funext x
          simp
      · obtain ⟨v, hv, hg⟩ := exists_h10_const_mul hU 0 (u j)
        refine ⟨v, ?_, ?_⟩
        · rw [hv]
          funext x
          simp
        · rw [hg]
          funext x
          simp
  | insert j s hj ih =>
      obtain ⟨v, hv, hg⟩ := ih
      obtain ⟨w, hw, hwg⟩ := exists_h10_const_mul hU (c j) (u j)
      obtain ⟨z, hz, hzg⟩ := exists_h10_add w v
      refine ⟨z, ?_, ?_⟩
      · rw [hz, hv, hw]
        funext x
        rw [Finset.sum_insert hj]
      · rw [hzg, hg, hwg]
        funext x
        rw [Finset.sum_insert hj]

private theorem flux_sum (B : Mat d) (c : ι → ℝ) (D : ι → Vec d) (w : Vec d) (s : Finset ι) :
    vecDot (matVecMul B (∑ j ∈ s, c j • D j) + 0) w =
      ∑ j ∈ s, c j * vecDot (matVecMul B (D j) + 0) w := by
  simp only [add_zero]
  change dotProduct (B.mulVec (∑ j ∈ s, c j • D j)) w =
    ∑ j ∈ s, c j * dotProduct (B.mulVec (D j)) w
  rw [Matrix.mulVec_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]

/-- A finite linear combination of solutions with homogeneous equation solves the problem with
the combined datum. -/
theorem isDirichletSolution_sum [Fintype ι] (hU : IsOpen U) {A : Vec d → Mat d} (c : ι → ℝ)
    {g : ι → Vec d → ℝ} {DG Du : ι → Vec d → Vec d} {u : ι → Vec d → ℝ}
    (h : ∀ j, IsDirichletSolution U A (fun _ => 0) (fun _ => 0) (g j) (DG j) (u j) (Du j))
    {g₀ : Vec d → ℝ} (hg₀ : g₀ =ᵐ[volume.restrict U] fun x => ∑ j, c j * g j x) :
    IsDirichletSolution U A (fun _ => 0) (fun _ => 0) g₀ (fun x => ∑ j, c j • DG j x)
      (fun x => ∑ j, c j * u j x) (fun x => ∑ j, c j • Du j x) := by
  classical
  have hG (j : ι) : ∃ G : H1Function U, G.toFun = g j ∧ G.grad = DG j := by
    obtain ⟨hg, hDg, hwg, -⟩ := h j
    exact ⟨⟨g j, DG j, hg, hDg, hwg⟩, rfl, rfl⟩
  have hV (j : ι) : ∃ V : H1Function U, V.toFun = u j ∧ V.grad = Du j := by
    obtain ⟨-, -, -, hu, hDu, hwu, -⟩ := h j
    exact ⟨⟨u j, Du j, hu, hDu, hwu⟩, rfl, rfl⟩
  have hZ (j : ι) : ∃ v : H10Function U,
      v.toH1Function.toFun =ᵐ[volume.restrict U] (fun x => u j x - g j x) ∧
      v.toH1Function.grad =ᵐ[volume.restrict U] fun x => Du j x - DG j x := by
    obtain ⟨-, -, -, -, -, -, ⟨v, hv, hf, hgr⟩, -⟩ := h j
    obtain ⟨hv⟩ := hv
    have ha : v.toH1Function.SupportedSmoothApproximation := by
      change v.toH1Function.toW1pFunction.SupportedSmoothApproximation
      rw [W1pFunction.toW1pFunction_toH1Function]
      exact hv
    exact ⟨v.toH1Function.toH10Function ha, hf, hgr⟩
  choose G hGf hGg using hG
  choose V hVf hVg using hV
  choose Z hZf hZg using hZ
  obtain ⟨Gs, hGsf, hGsg⟩ := exists_h1_sum c G Finset.univ
  obtain ⟨Vs, hVsf, hVsg⟩ := exists_h1_sum c V Finset.univ
  obtain ⟨Zs, hZsf, hZsg⟩ := exists_h10_sum hU c Z Finset.univ
  have eG : Gs.toFun = fun x => ∑ j, c j * g j x := by
    rw [hGsf]
    funext x
    exact Finset.sum_congr rfl fun j _ => by rw [hGf j]
  have eDG : Gs.grad = fun x => ∑ j, c j • DG j x := by
    rw [hGsg]
    funext x
    exact Finset.sum_congr rfl fun j _ => by rw [hGg j]
  have eV : Vs.toFun = fun x => ∑ j, c j * u j x := by
    rw [hVsf]
    funext x
    exact Finset.sum_congr rfl fun j _ => by rw [hVf j]
  have eDV : Vs.grad = fun x => ∑ j, c j • Du j x := by
    rw [hVsg]
    funext x
    exact Finset.sum_congr rfl fun j _ => by rw [hVg j]
  have hgm : MemLp g₀ 2 (volume.restrict U) := by
    have := Gs.memL2
    rw [eG] at this
    exact this.ae_eq hg₀.symm
  have hloc {a : Vec d → ℝ} (ha : MemLp a 2 (volume.restrict U)) :
      LocallyIntegrableOn a U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable (by norm_num))
  have hweakg : HasWeakGradientOn U g₀ (fun x => ∑ j, c j • DG j x) := by
    intro i
    have h1 := Gs.hasWeakPartialDerivOn i
    rw [eDG] at h1
    refine h1.congr_value_ae hU.measurableSet (hloc Gs.memL2) (hloc hgm) ?_ ?_
    · have h2 := Gs.gradMemL2 i
      rw [eDG] at h2
      exact hloc h2
    · rw [eG]
      exact hg₀.symm
  refine ⟨hgm, eDG ▸ Gs.gradMemL2, hweakg, eV ▸ Vs.memL2, eDV ▸ Vs.gradMemL2,
    eV ▸ eDV ▸ Vs.hasWeakGradient, ?_, fun ψ => ?_⟩
  · refine ⟨Zs.toH1Function.toW1pFunction, Zs.hasSupportedSmoothApproximation, ?_, ?_⟩
    · rw [H1Function.toW1pFunction_toFun, hZsf]
      have hall : ∀ᵐ x ∂volume.restrict U, ∀ j, (Z j).toH1Function.toFun x = u j x - g j x :=
        ae_all_iff.mpr fun j => hZf j
      filter_upwards [hall, hg₀] with x hx hx0
      rw [hx0, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rw [show (Z j).toH1Function.toFun x = u j x - g j x from hx j, mul_sub]
    · rw [H1Function.toW1pFunction_grad, hZsg]
      have hall : ∀ᵐ x ∂volume.restrict U, ∀ j,
          (Z j).toH1Function.grad x = Du j x - DG j x := ae_all_iff.mpr fun j => hZg j
      filter_upwards [hall] with x hx
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hx j, smul_sub]
  · have heq (j : ι) := (h j).2.2.2.2.2.2.2 ψ
    have e : (fun x => vecDot (matVecMul (A x) (∑ j, c j • Du j x) + 0)
        (ψ.toH1Function.grad x)) = fun x => ∑ j, c j *
          vecDot (matVecMul (A x) (Du j x) + 0) (ψ.toH1Function.grad x) := by
      funext x
      exact flux_sum (A x) c (fun j => Du j x) _ _
    have hint (j : ι) : IntegrableOn (fun x => c j *
        vecDot (matVecMul (A x) (Du j x) + 0) (ψ.toH1Function.grad x)) U :=
      Integrable.const_mul (heq j).1 (c j)
    refine ⟨?_, ?_, ?_⟩
    · rw [e]
      exact integrable_finsetSum _ fun j _ => hint j
    · simp only [zero_mul]
      exact integrable_zero _ _ _
    · have h0 (j : ι) : ∫ x in U, vecDot (matVecMul (A x) (Du j x) + 0)
          (ψ.toH1Function.grad x) = 0 := by
        have := (heq j).2.2
        simpa only [zero_mul, integral_zero] using this
      rw [(congrArg (fun f => ∫ x in U, f x) e), integral_finsetSum _ fun j _ => hint j]
      simp only [integral_const_mul, h0, mul_zero, Finset.sum_const_zero, zero_mul,
        integral_zero]

end IsotropicDrift.UpdateCells

end
