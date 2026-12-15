/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Graph
public import PDEFoundation.Sobolev.H1.CoefficientGradientAction
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# The principal diffusion form on the energy space

The operator `P` of Lemma `l.rough`(i): bounded, nonsymmetric, and coercive on `H¹₀(U)`.
-/

public section

open PDE MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace IsotropicDrift.Foundations.RoughDrift

noncomputable section

variable {d : ℕ} {U : Set (Vec d)} {a : CoeffField d} {κ M : ℝ}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Flux pairing as a bounded map from Euclidean vector `L²` to the energy dual. -/
def fluxIntoDual (hU : IsOpen U) :
    HilbertVectorLp U 2 →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (h10Gradient hU)).comp (innerSL ℝ)

/-- The flux functional pairs a native flux with the test gradient. -/
theorem fluxIntoDual_apply (hU : IsOpen U) {F : Vec d → Vec d}
    (hF : MemVectorL2On U F) (v : H10Function U) :
    fluxIntoDual hU hF.toHilbertVectorLp (toH10HilbertGraph hU v) =
      ∫ x in U, vecDot (F x) (v.toH1Function.grad x) := by
  rw [fluxIntoDual, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, h10Gradient_toH10HilbertGraph]
  exact (setIntegral_vecDot_eq_inner_of_ae_eq _ _ _ _
    hF.coeFn_toHilbertVectorLp v.toH1Function.gradMemL2.coeFn_toHilbertVectorLp).symm

private theorem ae_isMatrixPerturbationLE (ha : IsBoundedCoercive a U κ M) :
    ∀ᵐ x ∂volumeOn U, IsMatrixPerturbationLE (M + 1) (a x) (1 : Mat d) := by
  classical
  filter_upwards [ha.bound] with x hA ξ
  have he : matVecMul (a x - 1) ξ = matVecMul (a x) ξ - ξ := by
    change (a x - 1).mulVec ξ = (a x).mulVec ξ - ξ
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [he, sub_eq_add_neg]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [vecEuclideanNorm_neg, add_mul, one_mul]
  exact add_le_add_left (hA ξ) _

/-- Bounded action of a measurable nonsymmetric elliptic matrix field on vector `L²`. -/
def diffuseGradient (ha : IsBoundedCoercive a U κ M) :
    HilbertVectorLp U 2 →L[ℝ] HilbertVectorLp U 2 :=
  coefficientGradientActionCLM a (M + 1) (by linarith [ha.bound_nonneg])
    (fun i j => (ha.meas i j).aemeasurable) (ae_isMatrixPerturbationLE ha)

/-- Diffusion acts almost everywhere by matrix-vector multiplication. -/
theorem diffuseGradient_toHilbertVectorLp (ha : IsBoundedCoercive a U κ M)
    {G : Vec d → Vec d} (hG : MemVectorL2On U G) :
    diffuseGradient ha hG.toHilbertVectorLp =
      (ha.memVectorL2On_matVecMul hG).toHilbertVectorLp := by
  apply Lp.ext
  filter_upwards [coefficientGradientAction_coeFn a (M + 1)
    (fun i j => (ha.meas i j).aemeasurable)
    (ae_isMatrixPerturbationLE ha) hG.toHilbertVectorLp,
    hG.coeFn_toHilbertVectorLp,
    (ha.memVectorL2On_matVecMul hG).coeFn_toHilbertVectorLp] with x h₁ h₂ h₃
  change coefficientGradientAction a (M + 1) (fun i j => (ha.meas i j).aemeasurable)
    (ae_isMatrixPerturbationLE ha) hG.toHilbertVectorLp x = _
  rw [h₁, h₂, h₃]
  rfl

/-- Diffusion of a Euclidean vector gradient, paired with a zero-trace test. -/
@[expose] def principalIntoDual (hU : IsOpen U) (ha : IsBoundedCoercive a U κ M) :
    HilbertVectorLp U 2 →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ :=
  (fluxIntoDual hU).comp (diffuseGradient ha)

/-- The diffusion functional agrees with the flux integral. -/
theorem principalIntoDual_apply (hU : IsOpen U) (ha : IsBoundedCoercive a U κ M)
    {G : Vec d → Vec d} (hG : MemVectorL2On U G) (v : H10Function U) :
    principalIntoDual hU ha hG.toHilbertVectorLp (toH10HilbertGraph hU v) =
      ∫ x in U, vecDot (matVecMul (a x) (G x)) (v.toH1Function.grad x) := by
  rw [principalIntoDual, ContinuousLinearMap.comp_apply, diffuseGradient_toHilbertVectorLp]
  exact fluxIntoDual_apply hU (ha.memVectorL2On_matVecMul hG) v

/-- The principal bilinear form on zero-trace energy functions. -/
@[expose] def principalForm (hU : IsOpen U) (ha : IsBoundedCoercive a U κ M) :
    Rellich.H10HilbertGraph hU →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ :=
  (principalIntoDual hU ha).comp (h10Gradient hU)

/-- The principal form controls the squared Euclidean gradient with the ellipticity constant. -/
theorem mul_norm_gradient_sq_le_principalForm (hU : IsOpen U)
    (ha : IsBoundedCoercive a U κ M) (z : Rellich.H10HilbertGraph hU) :
    κ * ‖h10Gradient hU z‖ ^ 2 ≤ principalForm hU ha z z := by
  obtain ⟨v, rfl⟩ := exists_toH10HilbertGraph hU z
  rw [principalForm, ContinuousLinearMap.comp_apply, h10Gradient_toH10HilbertGraph,
    principalIntoDual_apply, ← setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp
      v.toH1Function.gradMemL2, ← integral_const_mul]
  refine integral_mono_ae
    ((integrableOn_vecNormSq_of_memVectorL2On v.toH1Function.gradMemL2).const_mul κ)
    (integrableOn_vecDot_of_memVectorL2On (ha.memVectorL2On_matVecMul
      v.toH1Function.gradMemL2) v.toH1Function.gradMemL2) ?_
  filter_upwards [ha.coercive] with x hx
  rw [vecDot_comm]
  exact hx _

/-- Boundedness of the domain converts gradient coercivity into Hilbert graph coercivity. -/
theorem isCoercive_principalForm (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hκ : 0 < κ)
    (ha : IsBoundedCoercive a U κ M) : IsCoercive (principalForm hU ha) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_sq_le_gradient hd hU hUB
  refine ⟨κ / C, div_pos hκ hC, fun z => ?_⟩
  calc
    κ / C * ‖z‖ * ‖z‖ = κ / C * ‖z‖ ^ 2 := by ring
    _ ≤ κ / C * (C * ‖h10Gradient hU z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hb z) (div_nonneg hκ.le hC.le)
    _ = κ * ‖h10Gradient hU z‖ ^ 2 := by field_simp
    _ ≤ _ := mul_norm_gradient_sq_le_principalForm hU ha z

end

end IsotropicDrift.Foundations.RoughDrift
