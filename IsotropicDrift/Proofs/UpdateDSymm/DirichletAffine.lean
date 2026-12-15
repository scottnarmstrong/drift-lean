/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchB.Linear
import PDEFoundation.Sobolev.WeakDerivative.Algebra

/-!
# The Dirichlet relation under affine changes of the datum (Section 11)

`isDirichletSolution_affine`: if `u` solves `-∇·(A ∇u) = 0` in `B` with the datum `G`, then
`σ u + c` solves it with the datum `σ G + c` (`B` of finite volume). Together with
`isDirichletSolution_congr` this carries the cell solutions of Section 11 along a motion, which
changes the datum `y_j` of the cell problem to `±y_j` plus a constant.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

variable {d : ℕ}

private theorem vecDot_smul_left_aff (c : ℝ) (a b : Vec d) : vecDot (c • a) b = c * vecDot a b := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Affine changes of the datum of the zero-load Dirichlet problem. -/
theorem isDirichletSolution_affine {B : Set (Vec d)} (hB : volume B ≠ ⊤) {A : Vec d → Mat d}
    {G u : Vec d → ℝ} {DG Du : Vec d → Vec d}
    (h : IsDirichletSolution B A (fun _ => 0) (fun _ => 0) G DG u Du) (σ c : ℝ) :
    IsDirichletSolution B A (fun _ => 0) (fun _ => 0) (fun x => σ * G x + c)
      (fun x => σ • DG x) (fun x => σ * u x + c) (fun x => σ • Du x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB.lt_top⟩
  have hconst : HasWeakGradientOn B (fun _ : Vec d => c) (fun _ => 0) := by
    convert HasWeakGradientOn.of_contDiff (U := B) (f := fun _ : Vec d => c)
      contDiff_const using 1
    funext x i
    simp only [fderiv_const_apply, zero_apply, Pi.zero_apply]
  have hc : MemLp (fun _ : Vec d => c) 2 (volume.restrict B) := memLp_const c
  have hl : ∀ {v : Vec d → ℝ}, MemLp v 2 (volume.restrict B) →
      LocallyIntegrable v (volumeOn B) := fun hv => hv.locallyIntegrable (by norm_num)
  have hsm : ∀ {v : Vec d → ℝ} {Dv : Vec d → Vec d}, MemLp v 2 (volume.restrict B) →
      (∀ i, MemLp (fun x => Dv x i) 2 (volume.restrict B)) →
      HasWeakGradientOn B v Dv →
      HasWeakGradientOn B (fun x => σ * v x + c) (fun x => σ • Dv x) := by
    intro v Dv hv hDv hw
    have := (hw.smul σ).add hconst ((hl hv).smul σ) (hl hc) (fun i => (hl (hDv i)).smul σ)
      (fun i => locallyIntegrable_const 0)
    convert this using 1
    funext x
    simp
  have hmem : ∀ {v : Vec d → ℝ}, MemLp v 2 (volume.restrict B) →
      MemLp (fun x => σ * v x + c) 2 (volume.restrict B) := fun hv =>
    (hv.const_mul σ).add hc
  have hvec : ∀ {Dv : Vec d → Vec d}, VecMemLp 2 B Dv → VecMemLp 2 B (fun x => σ • Dv x) :=
    fun hv i => (hv i).const_mul σ
  refine ⟨hmem h1, hvec h2, hsm h1 h2 h3, hmem h4, hvec h5, hsm h4 h5 h6, ?_, ?_⟩
  · have e1 : (fun x => (σ * u x + c) - (σ * G x + c)) =
        fun x => (u x - G x) + (σ - 1) * (u x - G x) := funext fun x => by ring
    have e2 : (fun x => σ • Du x - σ • DG x) =
        fun x => (Du x - DG x) + (σ - 1) • (Du x - DG x) := funext fun x => by module
    rw [e1, e2]
    exact Foundations.PatchB.isW10pIn_comb h7 h7 (σ - 1)
  · intro ψ
    obtain ⟨i1, i2, i3⟩ := h8 ψ
    have e : ∀ x, vecDot (matVecMul (A x) (σ • Du x) + (fun _ => (0 : Vec d)) x) (ψ.grad x) =
        σ * vecDot (matVecMul (A x) (Du x) + (fun _ => (0 : Vec d)) x) (ψ.grad x) := fun x => by
      have hm : matVecMul (A x) (σ • Du x) = σ • matVecMul (A x) (Du x) :=
        Matrix.mulVec_smul (A x) σ (Du x)
      simp only [hm, add_zero]
      exact vecDot_smul_left_aff σ _ _
    refine ⟨?_, ?_, ?_⟩
    · simp only [e]
      exact i1.const_mul σ
    · simpa only [zero_mul] using integrableOn_zero
    · simp only [e, zero_mul, integral_zero]
      rw [integral_const_mul, i3]
      simp

end IsotropicDrift.UpdateCovariance

end
