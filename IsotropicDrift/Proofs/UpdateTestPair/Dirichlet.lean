/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughDrift.WellPosed
import IsotropicDrift.Foundations.RoughGradient.Algebra
import PDEFoundation.Analysis.Newtonian.Matrix.ChangeLinear
import PDEFoundation.Sobolev.H1.Pairing

/-!
# Lax–Milgram for `-∇·(A∇u + G) = a` with zero trace (Section 11)

For a bounded open `U`, a bounded coercive coefficient `A`, a flux `G ∈ L²(U)` and a source
`a ∈ L²(U)`, the relation `IsDirichletSolution U A G a 0 0 u Du` has a solution. (The library
`exists_isDirichletSolution_zero` has no source; the existence is that of `existsUnique_weakSol`.)
-/

public section

open MeasureTheory PDE

namespace IsotropicDrift.Construction

open Foundations RoughDrift

variable {d : ℕ}

private theorem testPair_aesm_mat {μ : Measure (Vec d)} {A : Vec d → Mat d}
    (h : ∀ i j, AEStronglyMeasurable (fun x => A x i j) μ) : AEStronglyMeasurable A μ := by
  have : AEStronglyMeasurable (fun x => (fun i j => A x i j : Fin d → Fin d → ℝ)) μ :=
    aestronglyMeasurable_iff_aemeasurable.mpr
      (aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => (h i j).aemeasurable)
  exact this

/-- Bounded coercivity of the transpose coefficient gives that of the coefficient. -/
theorem testPair_isBoundedCoercive_of_transpose {c : Vec d → Mat d} {U : Set (Vec d)} {κ M : ℝ}
    (h : IsBoundedCoercive (fun x => (c x).transpose) U κ M) : IsBoundedCoercive c U κ M where
  meas i j := by simpa [Matrix.transpose_apply] using h.meas j i
  bound_nonneg := h.bound_nonneg
  bound := by
    filter_upwards [h.bound] with x hx ξ
    have := RoughGradient.vecEuclideanNorm_matVecMul_transpose_le h.bound_nonneg hx ξ
    simpa only [Matrix.transpose_transpose] using this
  coercive := by
    filter_upwards [h.coercive] with x hx ξ
    have e := MatChange.vecDot_matVecMul_left (c x) ξ ξ
    rw [vecDot_comm ξ (matVecMul (c x) ξ), e]
    exact hx ξ

/-- **Existence for `-∇·(A∇u + G) = a`, `u ∈ H¹₀(U)`.** -/
theorem testPair_exists_isDirichletSolution (hd : 3 ≤ d) {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {A : Vec d → Mat d} {μ M : ℝ} (hμ : 0 < μ)
    (hA : IsBoundedCoercive A U μ M) {G : Vec d → Vec d} (hG : MemVectorL2On U G)
    {a : Vec d → ℝ} (ha : MemLp a 2 (volume.restrict U)) :
    ∃ u Du, IsDirichletSolution U A G a (fun _ => 0) (fun _ => 0) u Du := by
  have hc : AEStronglyMeasurable A (volume.restrict U) := testPair_aesm_mat hA.meas
  obtain ⟨⟨u, hu0, hu⟩, -⟩ := existsUnique_weakSol hd hU hUb hc hμ hA.bound hA.coercive
    (e := fun _ => 0) (fun _ => MemLp.zero) ha (F := fun x => -G x)
    (fun i => (hG i).neg) (0 : H1Function U)
  obtain ⟨v, hv1, hv2⟩ := hu0
  have h0 : HasWeakGradientOn U (fun _ : Vec d => (0 : ℝ)) (fun _ => (0 : Vec d)) := by
    convert HasWeakGradientOn.of_contDiff (U := U) (f := fun _ : Vec d => (0 : ℝ))
      contDiff_const using 1
    funext x i
    simp only [fderiv_const_apply, zero_apply, Pi.zero_apply]
  refine ⟨u.toFun, u.grad, MemLp.zero, fun _ => MemLp.zero, h0, u.memL2,
    fun i => u.gradMemL2 i, u.hasWeakGradient, ?_, fun φ => ?_⟩
  · refine ⟨v.toH1Function.toW1pFunction, v.hasSupportedSmoothApproximation, ?_, ?_⟩
    · filter_upwards [hv1] with x hx
      simpa using hx.symm
    · filter_upwards [hv2] with x hx
      simpa using hx.symm
  · obtain ⟨hI, hE, heq⟩ := hu φ
    have hFI : IntegrableOn (fun x => vecDot (G x) (φ.grad x)) U :=
      integrableOn_vecDot_of_memVectorL2On hG φ.toH1Function.gradMemL2
    have hsI : IntegrableOn (fun x => a x * φ x) U :=
      integrableOn_mul_of_memL2On ha φ.toH1Function.memL2
    have hsplit : (fun x => vecDot (matVecMul (A x) (u.grad x) + G x) (φ.grad x)) =
        fun x => vecDot (matVecMul (A x) (u.grad x)) (φ.grad x) + vecDot (G x) (φ.grad x) := by
      funext x
      simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    refine ⟨?_, hsI, ?_⟩
    · rw [hsplit]
      exact hI.add hFI
    · rw [hsplit, integral_add hI hFI]
      have hneg : (∫ x in U, vecDot (-G x) (φ.grad x)) = -∫ x in U, vecDot (G x) (φ.grad x) := by
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      have hz : (∫ x in U, vecDot (0 : Vec d) (u.grad x) * φ.toFun x) = 0 := by
        have : (fun x => vecDot (0 : Vec d) (u.grad x) * φ.toFun x) = fun _ => (0 : ℝ) := by
          funext x
          simp [vecDot]
        rw [this]
        simp
      rw [hz, add_zero, hneg] at heq
      linarith only [heq]

end IsotropicDrift.Construction

end
