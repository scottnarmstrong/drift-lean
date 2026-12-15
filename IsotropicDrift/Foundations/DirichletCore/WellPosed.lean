/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
public import IsotropicDrift.Foundations.RoughDrift.Defs
public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.RoughDrift.WellPosed
import PDEFoundation.Sobolev.H1.Pairing

/-!
# Dirichlet solutions in the comparison formulations

The paper, Section 15,
using l.rough(i) at Section 6.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U : Set (Vec d)} {c : Vec d → Mat d} {b : Vec d → Vec d}

private theorem zero_vecDot (v : Vec d) : vecDot 0 v = 0 := by
  simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

private theorem isWeakSol_zero_flux_iff {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (u : H1Function U) :
    IsWeakSol U c b f 0 u ↔ IsWeakSolution U c b f u := by
  constructor
  · intro h φ
    obtain ⟨hA, hB, hEq⟩ := h φ
    exact ⟨hA, hB, integrableOn_mul_of_memL2On hf φ.toH1Function.memL2,
      by simpa only [Pi.zero_apply, zero_vecDot, integral_zero, add_zero] using hEq⟩
  · intro h φ
    obtain ⟨hA, hB, _, hEq⟩ := h φ
    exact ⟨hA, hB, by simpa only [Pi.zero_apply, zero_vecDot, integral_zero, add_zero] using hEq⟩

/-- The comparison's weak Dirichlet equation with a prescribed H¹ lift is
well posed. The ellipticity constant is qualitative here, as in Section 15. -/
theorem uniquelySolvable_weakSolution (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hc : AEStronglyMeasurable c (volume.restrict U)) {κ M : ℝ} (hκ : 0 < κ)
    (hM : ∀ᵐ x ∂volume.restrict U, ∀ v, vecEuclideanNorm (matVecMul (c x) v) ≤ M * vecEuclideanNorm v)
    (hEll : ∀ᵐ x ∂volume.restrict U, ∀ v, κ * vecNormSq v ≤ vecDot v (matVecMul (c x) v))
    (hb : ∀ i : Fin d, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict U))
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) (G : H1Function U) :
    UniquelySolvable (fun u => SameTrace u G ∧ IsWeakSolution U c b f u) := by
  obtain ⟨⟨u, hUG, hUeq⟩, huniq⟩ := existsUnique_weakSol hd hU hUb hc hκ hM hEll hb hf
    (F := 0) (fun _ => MemLp.zero) G
  refine ⟨⟨u, hUG, (isWeakSol_zero_flux_iff hf u).1 hUeq⟩, ?_⟩
  intro v w hv hw
  exact (huniq v w hv.1 ((isWeakSol_zero_flux_iff hf v).2 hv.2)
    hw.1 ((isWeakSol_zero_flux_iff hf w).2 hw.2)).1

/-- A drift-free weak solution with lift G supplies the constitutive theorem's
Dirichlet input for V, Section 11 and Section 15. -/
theorem isDirichletSolution_of_driftFree {F : Vec d → ℝ} {G V : H1Function U}
    (hVG : SameTrace V G) (hV : IsWeakSolution U c 0 F V) :
    IsDirichletSolution U c 0 F G.toFun G.grad V.toFun V.grad := by
  refine ⟨G.memL2, G.gradMemL2, G.hasWeakGradient, V.memL2, V.gradMemL2, V.hasWeakGradient,
    ?_, ?_⟩
  · obtain ⟨v, hv, hDv⟩ := hVG
    exact ⟨v.toH1Function.toW1pFunction, v.hasSupportedSmoothApproximation,
      hv.mono (fun _ h => h.symm), hDv.mono (fun _ h => h.symm)⟩
  · intro t
    obtain ⟨hA, _, hF, hEq⟩ := hV t
    simp only [Pi.zero_apply, zero_vecDot, zero_mul, integral_zero, add_zero] at hEq
    simpa only [Pi.zero_apply, add_zero] using ⟨hA, hF, hEq⟩

/-- The `Frozen` weak equation with scalar coefficient and zero drift has
the Poisson form used in the duality test, Section 15. -/
theorem poisson_equation_of_weakSolution {σ : ℝ} {F : Vec d → ℝ} {w : H1Function U}
    (hw : IsWeakSolution U (fun _ => σ • (1 : Mat d)) 0 F w) (t : H10Function U) :
    σ * (∫ x in U, vecDot (w.grad x) (t.grad x)) = ∫ x in U, F x * t x := by
  have heq := (hw t).2.2.2
  have hCoeff (x : Vec d) :
      vecDot (matVecMul (σ • (1 : Mat d)) (w.grad x)) (t.grad x) =
        σ * vecDot (w.grad x) (t.grad x) := by
    change ((σ • (1 : Mat d)).mulVec (w.grad x)) ⬝ᵥ t.grad x = _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
    rfl
  simp only [Pi.zero_apply, zero_vecDot, zero_mul, integral_zero, add_zero, hCoeff,
    integral_const_mul] at heq
  exact heq

/-- The scalar-coefficient Dirichlet problem is well posed with the same lift,
as used for w and w_G at Section 15. -/
theorem uniquelySolvable_scalar_weakSolution (hd : 3 ≤ d)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) {σ : ℝ} (hσ : 0 < σ)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) (G : H1Function U) :
    UniquelySolvable (fun w => SameTrace w G ∧
      IsWeakSolution U (fun _ => σ • (1 : Mat d)) 0 f w) := by
  have he (v : Vec d) : matVecMul (σ • (1 : Mat d)) v = σ • v :=
    (Matrix.smul_mulVec _ _ _).trans (congrArg (σ • ·) (Matrix.one_mulVec _))
  have hM : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      vecEuclideanNorm (matVecMul (σ • (1 : Mat d)) v) ≤ σ * vecEuclideanNorm v :=
    Filter.Eventually.of_forall fun _ v => by
      rw [he, vecEuclideanNorm_smul, abs_of_pos hσ]
  have hEll : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      σ * vecNormSq v ≤ vecDot v (matVecMul (σ • (1 : Mat d)) v) :=
    Filter.Eventually.of_forall fun _ v => by
      rw [he]
      change σ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (σ • v)
      rw [dotProduct_smul, smul_eq_mul]
  exact uniquelySolvable_weakSolution hd hU hUb aestronglyMeasurable_const
    hσ hM hEll (fun _ => MemLp.zero) hf G

end IsotropicDrift.Foundations.DirichletCore
