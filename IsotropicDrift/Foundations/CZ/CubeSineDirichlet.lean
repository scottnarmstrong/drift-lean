/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.CubeSineExpansion
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! # Signed Dirichlet data and the inverse eigenvalues

Section 16 of an earlier version. A continuous signed functional
on H¹₀ has a Dirichlet representative. Its sine coefficients are the
signed coefficients divided by the eigenvalues.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace IsotropicDrift.Foundations.CZ

open PDE RoughDrift

noncomputable section

variable {d : ℕ}

local notation "H₀[" z "," R "]" => Rellich.H10HilbertGraph (isOpen_cube z R)

private def sineCoefficient (z : Vec d) {R : ℝ} (hR : 0 < R)
    (v : H₀[z,R]) (k : CubeSineIndex d) : ℝ :=
  ⟪cubeSineLp z hR k, h10Value (isOpen_cube z R) v⟫_ℝ

private theorem hasSum_sineCoefficient_sq (z : Vec d) {R : ℝ} (hR : 0 < R)
    (v : H₀[z,R]) :
    HasSum (fun k => sineCoefficient z hR v k ^ 2) (‖h10Value (isOpen_cube z R) v‖ ^ 2) := by
  let b := cubeDirichletSineBasis z hR
  let f := h10Value (isOpen_cube z R) v
  have h := b.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  apply h.congr
  intro s
  refine Finset.sum_congr rfl fun k _ => ?_
  change ⟪f, cubeDirichletSineBasis z hR k⟫_ℝ * ⟪cubeDirichletSineBasis z hR k, f⟫_ℝ =
    sineCoefficient z hR v k ^ 2
  rw [cubeDirichletSineBasis_apply, ← real_inner_comm f, pow_two]
  rfl

private theorem hasSum_eigenvalue_mul_sineCoefficient_sq (z : Vec d) {R : ℝ} (hR : 0 < R)
    (v : H₀[z,R]) :
    HasSum (fun k => cubeDirichletEigenvalue R k.val * sineCoefficient z hR v k ^ 2)
      (‖h10Gradient (isOpen_cube z R) v‖ ^ 2) := by
  let A := h10Gradient (isOpen_cube z R)
  have h := (hasSum_cubeSineGraph z hR v).mapL ((innerSL ℝ (A v)).comp A)
  change HasSum _ ⟪A v, A v⟫_ℝ at h
  rw [real_inner_self_eq_norm_sq] at h
  apply h.congr
  intro s
  refine Finset.sum_congr rfl fun k _ => ?_
  change ⟪A v, A (sineCoefficient z hR v k • cubeSineGraph z hR k)⟫_ℝ = _
  rw [map_smul, real_inner_smul_right, ← real_inner_comm (A v), inner_gradient_cubeSineGraph]
  change sineCoefficient z hR v k * (cubeDirichletEigenvalue R k.val * sineCoefficient z hR v k) = _
  ring

private theorem cubeDirichletEigenvalue_pos [NeZero d] {R : ℝ} (hR : 0 < R)
    (k : CubeSineIndex d) : 0 < cubeDirichletEigenvalue R k.val := by
  refine lt_of_lt_of_le ?_ (cube_dirichlet_eigenvalue_lower_bound R k.prop)
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  positivity [Real.pi_pos]

private theorem dirichletForm_coercive [NeZero d] (z : Vec d) {R : ℝ} (hR : 0 < R)
    (v : H₀[z,R]) :
    (1 + (R ^ 2 / ((d : ℝ) * Real.pi ^ 2)))⁻¹ * ‖v‖ ^ 2 ≤ ‖h10Gradient (isOpen_cube z R) v‖ ^ 2 := by
  let b := (d : ℝ) * Real.pi ^ 2 / R ^ 2
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hb : 0 < b := by dsimp only [b]; positivity [Real.pi_pos]
  have h₁ := (hasSum_sineCoefficient_sq z hR v).mul_left b
  have h₂ := hasSum_eigenvalue_mul_sineCoefficient_sq z hR v
  have hn : b * ‖h10Value (isOpen_cube z R) v‖ ^ 2 ≤ ‖h10Gradient (isOpen_cube z R) v‖ ^ 2 := by
    rw [← h₁.tsum_eq, ← h₂.tsum_eq]
    exact h₁.summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right
      (cube_dirichlet_eigenvalue_lower_bound R k.prop) (sq_nonneg _)) h₂.summable
  have hn' : ‖h10Value (isOpen_cube z R) v‖ ^ 2 ≤
      b⁻¹ * ‖h10Gradient (isOpen_cube z R) v‖ ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ hb, mul_comm]
    exact hn
  rw [norm_sq_h10HilbertGraph, ← show b⁻¹ = R ^ 2 / ((d : ℝ) * Real.pi ^ 2) by
    unfold b; rw [inv_div]]
  apply (inv_mul_le_iff₀ (by positivity : 0 < 1 + b⁻¹)).mpr
  rw [add_mul, one_mul]
  exact (add_le_add hn' (le_refl _)).trans_eq (add_comm _ _)

/-- The signed Dirichlet representative of a continuous functional has
an unconditional H¹₀ expansion with coefficients divided by the Dirichlet
eigenvalues. Its L² norm and gradient energy have the corresponding
Parseval expansions. -/
theorem exists_cube_dirichlet_sine_expansion [NeZero d] (z : Vec d) {R : ℝ} (hR : 0 < R)
    (F : H₀[z,R] →L[ℝ] ℝ) :
    let a := fun k : CubeSineIndex d => F (cubeSineGraph z hR k)
    let mu := fun k : CubeSineIndex d => cubeDirichletEigenvalue R k.val
    ∃ v : H₀[z,R],
      (∀ w : H₀[z,R], ⟪h10Gradient (isOpen_cube z R) v, h10Gradient (isOpen_cube z R) w⟫_ℝ = F w) ∧
      HasSum (fun k => (a k / mu k) • cubeSineGraph z hR k) v ∧
      HasSum (fun k => (a k / mu k) ^ 2) (‖h10Value (isOpen_cube z R) v‖ ^ 2) ∧
      HasSum (fun k => (a k) ^ 2 / mu k) (‖h10Gradient (isOpen_cube z R) v‖ ^ 2) := by
  let hU := isOpen_cube z R
  let A := h10Gradient hU
  let B : H₀[z,R] →L[ℝ] H₀[z,R] →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ A).comp ((innerSL ℝ).comp A)
  have hB (v w : H₀[z,R]) : B v w = ⟪A v, A w⟫_ℝ := rfl
  have hc : IsCoercive B := by
    refine ⟨(1 + R ^ 2 / ((d : ℝ) * Real.pi ^ 2))⁻¹, by positivity, fun v => ?_⟩
    rw [hB, real_inner_self_eq_norm_sq, mul_assoc, ← pow_two]
    exact dirichletForm_coercive z hR v
  let E := hc.continuousLinearEquivOfBilin
  let v := E.symm ((InnerProductSpace.toDual ℝ H₀[z,R]).symm F)
  have hv (w : H₀[z,R]) : ⟪A v, A w⟫_ℝ = F w := by
    rw [← hB, ← hc.continuousLinearEquivOfBilin_apply]
    change ⟪E (E.symm _), w⟫_ℝ = _
    rw [E.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  have ha (k : CubeSineIndex d) :
      F (cubeSineGraph z hR k) / cubeDirichletEigenvalue R k.val = sineCoefficient z hR v k := by
    rw [← hv, real_inner_comm, inner_gradient_cubeSineGraph, mul_comm,
      mul_div_cancel_right₀ _ (cubeDirichletEigenvalue_pos hR k).ne']
    rfl
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · simp only [ha]
    exact hasSum_cubeSineGraph z hR v
  · simpa only [ha] using hasSum_sineCoefficient_sq z hR v
  · apply (hasSum_eigenvalue_mul_sineCoefficient_sq z hR v).congr
    intro s
    refine Finset.sum_congr rfl fun k _ => ?_
    change cubeDirichletEigenvalue R k.val * sineCoefficient z hR v k ^ 2 =
      F (cubeSineGraph z hR k) ^ 2 / cubeDirichletEigenvalue R k.val
    rw [← ha]
    field_simp [(cubeDirichletEigenvalue_pos hR k).ne']

end

end IsotropicDrift.Foundations.CZ
