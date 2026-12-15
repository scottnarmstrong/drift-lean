/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Principal

/-!
# The zero-trace linear solve

The Lax–Milgram solution used at Section 11,
represented on the Sobolev Hilbert graph.
-/

public section

open MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE RoughDrift

variable {d : ℕ} {U : Set (Vec d)} {a : Vec d → Mat d} {μ M : ℝ}

/-- The canonical zero-trace solution of the linear flux equation on the
Sobolev Hilbert graph (Section 11). The input flux is already extended
by zero off its intended source set. -/
@[expose] noncomputable def patchDirichletGraph (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hμ : 0 < μ) (ha : IsBoundedCoercive a U μ M)
    (F : HilbertVectorLp U 2) : Rellich.H10HilbertGraph hU :=
  (isCoercive_principalForm hd hU hUB hμ ha).continuousLinearEquivOfBilin.symm
    ((toDual ℝ (Rellich.H10HilbertGraph hU)).symm (-fluxIntoDual hU F))

/-- The graph solution is characterized uniquely by the weak equation
(Section 11). -/
theorem eq_patchDirichletGraph_iff (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hμ : 0 < μ) (ha : IsBoundedCoercive a U μ M)
    (F : HilbertVectorLp U 2) (z : Rellich.H10HilbertGraph hU) :
    z = patchDirichletGraph hd hU hUB hμ ha F ↔
      ∀ v : Rellich.H10HilbertGraph hU, principalForm hU ha z v = -fluxIntoDual hU F v := by
  let hco := isCoercive_principalForm hd hU hUB hμ ha
  let A := hco.continuousLinearEquivOfBilin
  let f := (toDual ℝ (Rellich.H10HilbertGraph hU)).symm (-fluxIntoDual hU F)
  have hf (v : Rellich.H10HilbertGraph hU) : ⟪f, v⟫_ℝ = -fluxIntoDual hU F v := by
    dsimp only [f]
    rw [toDual_symm_apply, neg_apply]
  change z = A.symm f ↔ _
  constructor
  · rintro rfl v
    rw [← hco.continuousLinearEquivOfBilin_apply, show
      hco.continuousLinearEquivOfBilin (A.symm f) = f from A.apply_symm_apply f, hf]
  · intro h
    have hAz : f = A z := hco.unique_continuousLinearEquivOfBilin
      (fun v => (hf v).trans (h v).symm)
    exact (A.symm_apply_apply z).symm.trans (congrArg A.symm hAz.symm)

/-- The solution of Section 11 in the existing representative-level
Dirichlet relation. Square integrability of the already restricted load
suffices for this existence step. -/
theorem exists_patch_dirichlet_solution (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hμ : 0 < μ) (ha : IsBoundedCoercive a U μ M)
    (F : Vec d → Vec d) (hF : MemVectorL2On U F) :
    ∃ w : H10Function U,
      toH10HilbertGraph hU w = patchDirichletGraph hd hU hUB hμ ha hF.toHilbertVectorLp ∧
      IsDirichletSolution U a F (fun _ => 0) (fun _ => 0) (fun _ => 0) w w.grad := by
  obtain ⟨w, hw⟩ := exists_toH10HilbertGraph hU
    (patchDirichletGraph hd hU hUB hμ ha hF.toHilbertVectorLp)
  refine ⟨w, hw, ?_⟩
  have hsol := (eq_patchDirichletGraph_iff hd hU hUB hμ ha hF.toHilbertVectorLp
    (toH10HilbertGraph hU w)).mp hw
  change IsDirichletSolution U a F (fun _ => 0) 0 0 w.toH1Function.toFun w.toH1Function.grad
  refine ⟨MemLp.zero, fun _ => MemLp.zero, ?_, w.toH1Function.memL2,
    fun i => w.toH1Function.gradMemL2 i, w.toH1Function.hasWeakGradient, ?_, ?_⟩
  · convert HasWeakGradientOn.of_contDiff (U := U) (f := fun _ : Vec d => (0 : ℝ))
      contDiff_const using 1
    funext x i
    simp only [fderiv_const_apply, zero_apply, Pi.zero_apply]
  · refine ⟨w.toH1Function.toW1pFunction, w.hasSupportedSmoothApproximation,
      Filter.Eventually.of_forall fun x => ?_, Filter.Eventually.of_forall fun x => ?_⟩
    · exact (sub_zero (w.toH1Function.toFun x)).symm
    · exact (sub_zero (w.toH1Function.grad x)).symm
  · intro φ
    have h := hsol (toH10HilbertGraph hU φ)
    rw [principalForm, ContinuousLinearMap.comp_apply, h10Gradient_toH10HilbertGraph,
      principalIntoDual_apply, fluxIntoDual_apply] at h
    have haI := integrableOn_vecDot_of_memVectorL2On
      (ha.memVectorL2On_matVecMul w.toH1Function.gradMemL2) φ.toH1Function.gradMemL2
    have hFI := integrableOn_vecDot_of_memVectorL2On hF φ.toH1Function.gradMemL2
    have he : (fun x => vecDot (matVecMul (a x) (w.toH1Function.grad x) + F x)
        (φ.toH1Function.grad x)) =
        fun x => vecDot (matVecMul (a x) (w.toH1Function.grad x)) (φ.toH1Function.grad x) +
          vecDot (F x) (φ.toH1Function.grad x) := by
      funext x
      simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    refine ⟨?_, by simp only [zero_mul]; exact integrable_zero _ _ _, ?_⟩
    · rw [he]
      exact haI.add hFI
    · rw [he, integral_add haI hFI, h, neg_add_cancel]
      simp only [zero_mul, integral_zero]

end IsotropicDrift.Foundations.PatchCore
