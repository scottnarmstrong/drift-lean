/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import IsotropicDrift.Foundations.RoughDrift.Adjoint
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import IsotropicDrift.Foundations.SolutionOperators.Duality

/-!
# Well-posedness for the unit-trace equation

The existence, uniqueness, and nonnegativity steps of the repair argument
(Section 13).
-/

public section

open PDE MeasureTheory

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift

variable {d : ℕ} {W : Set (Vec d)} {a : CoeffField d} {F : Vec d → Vec d}

private theorem vecDot_flux (A : Mat d) (p q z : Vec d) (v : ℝ) :
    vecDot (matVecMul A p + v • q) z =
      vecDot (matVecMul A p) z + vecDot q z * v := by
  simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _ |>.trans (mul_comm _ _)

/-- Existence and a.e. uniqueness for the equation and trace in Section 13.
The solution is a.e. nonnegative by the duality argument of the paper. -/
theorem exists_unique_nonneg_unit_trace (hd : 3 ≤ d) (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) {κ M : ℝ} (hκ : 0 < κ)
    (ha : AEStronglyMeasurable a (volume.restrict W))
    (hM : ∀ᵐ x ∂volume.restrict W, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x) ξ) ≤ M * vecEuclideanNorm ξ)
    (hell : ∀ᵐ x ∂volume.restrict W, ∀ ξ : Vec d,
      κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ))
    (hF : ∀ i : Fin d, MemLp (fun x => F x i) (2 * d : ℕ) (volume.restrict W)) :
    ∃ u : H1Function W,
      (∃ z : H10Function W, (fun x => u x - 1) =ᵐ[volume.restrict W] z.toFun ∧
        u.grad =ᵐ[volume.restrict W] z.grad) ∧
      IsWeakAdjointSol a F W u ∧ (∀ᵐ x ∂volume.restrict W, 0 ≤ u x) ∧
      ∀ v : H1Function W,
        (∃ z : H10Function W, (fun x => v x - 1) =ᵐ[volume.restrict W] z.toFun ∧
          v.grad =ᵐ[volume.restrict W] z.grad) →
        IsWeakAdjointSol a F W v →
        u.toFun =ᵐ[volume.restrict W] v.toFun ∧ u.grad =ᵐ[volume.restrict W] v.grad := by
  have hac := isBoundedCoercive_of ha hM hell
  have hFc := memDriftLpOn_of_components hF
  obtain ⟨⟨u, huT, hu⟩, huniq⟩ := existsUnique_adjointSol hd hW hWb ha hκ hM hell hF
  have huS := SolutionOperators.isWeakAdjointSol_of_unitTrace_flux hd hW hWb hac hFc
    huT (fun φ => (hu φ).2)
  refine ⟨u, huT, huS, SolutionOperators.ae_nonneg_of_adjointSol hd hW hWb hκ hac hFc huS huT,
    fun v hvT hv => ?_⟩
  have huv := huniq u v ⟨huT, hu⟩ ⟨hvT, fun φ => ?_⟩
  · exact ⟨huv, grad_ae_eq_of_ae_eq hW u v huv⟩
  · obtain ⟨hi₁, hi₂, heq⟩ := hv φ
    simp only [vecDot_flux]
    exact ⟨hi₁.add hi₂, (integral_add hi₁ hi₂).trans heq⟩

/-- The separated adjoint equation implies the weak divergence-form equation used by
truncation in Section 13. -/
theorem to_divergence_form {u : H1Function W} (hu : IsWeakAdjointSol a F W u) :
    IsWeakDivergenceFormH10SolutionOn (fun x => (a x).transpose) W u 0
      (fun x => u x • F x) := by
  intro φ
  obtain ⟨hi₁, hi₂, heq⟩ := hu φ
  have hmul (x : Vec d) :
      vecDot (u x • F x) (φ.grad x) = vecDot (F x) (φ.grad x) * u x := by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _ |>.trans (mul_comm _ _)
  refine ⟨⟨hi₁, ?_, ?_⟩, ?_⟩
  · simp only [Pi.zero_apply, zero_mul, integrableOn_zero]
  · simpa only [hmul] using hi₂
  · simpa only [hmul, Pi.zero_apply, zero_mul, integral_zero, zero_sub] using
      eq_neg_of_add_eq_zero_left heq

end IsotropicDrift.Foundations.UnitCore
