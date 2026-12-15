/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Defs
public import PDEFoundation.Sobolev.H1.Algebra
import IsotropicDrift.Foundations.ConstitutiveCore.AffineReflection
import IsotropicDrift.Foundations.RoughDrift.WellPosed
import IsotropicDrift.Foundations.RoughDrift.Comparison
import IsotropicDrift.Foundations.CoarseGrained.Inversion
import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Sobolev.Ch4.H10Algebra

/-!
# The harmonic comparison with affine data

Subtract the affine function, solve the homogeneous Dirichlet problem
for the discrepancy, and apply the weak maximum principle above and below
(Section 11).
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {U : Set (Vec d)}

private theorem matVecMul_one (v : Vec d) : matVecMul 1 v = v :=
  Matrix.one_mulVec v

private theorem setIntegral_affine_grad_pairing_eq_zero (hUb : Bornology.IsBounded U)
    (pp : Vec d) (φ : H10Function U) :
    ∫ x in U, vecDot pp (φ.grad x) = 0 := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  simp only [vecDot]
  rw [integral_finsetSum _ (fun i _ => ((φ.gradMemL2 i).integrable (by norm_num)).const_mul _)]
  simp only [integral_const_mul, setIntegral_grad_h10_eq_zero hUb φ, mul_zero, Finset.sum_const_zero]

private theorem isWeakSol_one_zero_of_pairing_eq_zero (u : H1Function U)
    (hu : ∀ φ : H10Function U, ∫ x in U, vecDot (u.grad x) (φ.grad x) = 0) :
    IsWeakSol U (fun _ => (1 : Mat d)) 0 0 0 u := by
  intro φ
  have he (r : Vec d) : vecDot 0 r = 0 := by
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  simp only [matVecMul_one, Pi.zero_apply, he, zero_mul, integral_zero, add_zero]
  exact ⟨integrableOn_vecDot_of_memVectorL2On u.gradMemL2 φ.gradMemL2,
    integrable_zero _ _ _, hu φ⟩

private theorem pairing_eq_zero_of_isWeakSol_one_zero {u : H1Function U}
    (hu : IsWeakSol U (fun _ => (1 : Mat d)) 0 0 0 u) (φ : H10Function U) :
    ∫ x in U, vecDot (u.grad x) (φ.grad x) = 0 := by
  have he (r : Vec d) : vecDot 0 r = 0 := by
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  simpa only [matVecMul_one, Pi.zero_apply, he, zero_mul, integral_zero, add_zero] using (hu φ).2.2

/-- The same-trace harmonic replacement of G obeys the affine error
bound in Section 11. The maximum principle is applied to the signed
difference from the affine function. -/
theorem exists_harmonic_affine_comparison (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (G : H1Function U) (pp : Vec d) {b : ℝ}
    (hG : ∀ᵐ x ∂volume.restrict U, |G.toFun x - vecDot pp x| ≤ b) :
    ∃ Vbar : H1Function U,
      SameTrace Vbar G ∧
      (∀ φ : H10Function U, ∫ x in U, vecDot (Vbar.grad x) (φ.grad x) = 0) ∧
      ∀ᵐ x ∂volume.restrict U, |Vbar.toFun x - vecDot pp x| ≤ b := by
  obtain ⟨g, hgv, hgg⟩ := exists_h1_linear_datum hU hUb pp
  let L : H1Function U := G - g
  let c : Vec d → Mat d := fun _ => 1
  let e : Vec d → Vec d := 0
  have hc : AEStronglyMeasurable c (volume.restrict U) := aestronglyMeasurable_const
  have hM : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (c x) ξ) ≤ 1 * vecEuclideanNorm ξ :=
    Eventually.of_forall fun _ _ => by simp only [c, matVecMul_one, one_mul, le_refl]
  have hκ : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      1 * vecNormSq ξ ≤ vecDot ξ (matVecMul (c x) ξ) :=
    Eventually.of_forall fun _ _ => by simp only [c, matVecMul_one, one_mul, vecNormSq, le_refl]
  have he : ∀ i : Fin d, MemLp (fun x => e x i) (2 * d : ℕ) (volume.restrict U) :=
    fun _ => MemLp.zero
  obtain ⟨u, huL, hus⟩ := (existsUnique_weakSol (e := e) hd hU hUb hc zero_lt_one hM hκ he
    (f := 0) MemLp.zero (F := 0) (fun _ => MemLp.zero) L).1
  obtain ⟨v, hv, hvg⟩ := huL
  let v₀ := h10Sub v v
  have hv₀ (x : Vec d) : v₀.toFun x = 0 := sub_self _
  have hneg : SameTrace (-u) (-L) := by
    refine ⟨h10Sub v₀ v, ?_, ?_⟩
    · filter_upwards [hv] with x hx
      simp only [H1Function.neg_toFun]
      change -(u.toFun x) - -(L.toFun x) = v₀.toFun x - v.toFun x
      rw [hv₀ x]
      linarith only [hx]
    · filter_upwards [hvg] with x hx
      simp only [H1Function.neg_grad]
      change -u.grad x - -L.grad x = (v.grad x - v.grad x) - v.grad x
      calc
        _ = -(u.grad x - L.grad x) := by abel
        _ = _ := by rw [hx, sub_self, zero_sub]
  have huNeg : IsWeakSol U c e 0 0 (-u) := by
    apply isWeakSol_one_zero_of_pairing_eq_zero
    intro φ
    simp only [H1Function.neg_grad]
    have h := pairing_eq_zero_of_isWeakSol_one_zero hus φ
    rw [show (fun x => vecDot (-(u.grad x)) (φ.grad x)) =
        (fun x => -vecDot (u.grad x) (φ.grad x)) by
      funext x
      simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib], integral_neg, h, neg_zero]
  have hL : ∀ᵐ x ∂volume.restrict U, |L.toFun x| ≤ b := by
    simpa only [L, H1Function.sub_toFun, hgv] using hG
  have h₁ := weakSol_le hd hU hUb hc zero_lt_one hM hκ he (show SameTrace u L from ⟨v, hv, hvg⟩) hus b
    ⟨v₀, by
      filter_upwards [hL] with x hx
      rw [hv₀ x]
      exact (max_eq_right (sub_nonpos.mpr (abs_le.mp hx).2)).symm⟩
  have h₂ := weakSol_le hd hU hUb hc zero_lt_one hM hκ he hneg huNeg b
    ⟨v₀, by
      filter_upwards [hL] with x hx
      rw [hv₀ x]
      change 0 = max (-(L.toFun x) - b) 0
      exact (max_eq_right (by linarith only [(abs_le.mp hx).1])).symm⟩
  refine ⟨u + g, ?_, ?_, ?_⟩
  · refine ⟨v, ?_, ?_⟩
    · filter_upwards [hv] with x hx
      simp only [H1Function.add_toFun]
      simpa only [L, H1Function.sub_toFun, sub_sub_eq_add_sub] using hx
    · filter_upwards [hvg] with x hx
      simp only [H1Function.add_grad]
      simpa only [L, H1Function.sub_grad, sub_sub_eq_add_sub] using hx
  · intro φ
    rw [show (fun x => vecDot ((u + g).grad x) (φ.grad x)) =
        (fun x => vecDot (u.grad x) (φ.grad x) + vecDot pp (φ.grad x)) by
      funext x
      simp only [H1Function.add_grad, hgg, vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]]
    let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
    rw [integral_add (integrableOn_vecDot_of_memVectorL2On u.gradMemL2 φ.gradMemL2)
      (integrableOn_vecDot_of_memVectorL2On (fun i => memLp_const (pp i)) φ.gradMemL2),
      pairing_eq_zero_of_isWeakSol_one_zero hus, setIntegral_affine_grad_pairing_eq_zero hUb, add_zero]
  · filter_upwards [h₁, h₂] with x hx hy
    simp only [H1Function.add_toFun, hgv, add_sub_cancel_right]
    change -(u.toFun x) ≤ b at hy
    exact abs_le.mpr ⟨by linarith only [hy], hx⟩

end IsotropicDrift.Foundations.ConstitutiveCore
