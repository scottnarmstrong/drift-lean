/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.Cube
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare
import IsotropicDrift.Foundations.CZ.CubeSineWeak
import IsotropicDrift.Foundations.NewtonForms.CubePoisson
import IsotropicDrift.Foundations.NewtonForms.CubeSobolev

/-! # The cube Dirichlet estimates in the forms used by Sections 11 and 15

* Section 11, proof of the constitutive estimate: for `φ ∈ H¹₀(U)` with
  `-σ Δφ = η` on a cube `U` of side `R`,
  `‖∇²φ‖₂ + R⁻¹ ‖∇φ‖₂ ≤ 2 σ⁻¹ ‖η‖₂`.
* Section 15, `Poisson solutions`: for `σ ≥ 1/2`, `‖∇²φ‖₂ ≤ 2 ‖η‖₂`,
  `‖∇φ‖₂ ≤ R ‖η‖₂`, and, for measurable `E ⊆ U`,
  `‖∇φ‖_{L²(E)} ≤ C(d) |E|^{1/d} σ⁻¹ ‖η‖₂` (Sobolev and Hölder).

All norms are for Lebesgue measure on the cube.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonForms

open PDE CZ

variable {d : ℕ}

local notation "Q" => Extension.openCube

private theorem sqrt_grad_le [NeZero d] (z : Vec d) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {η : Vec d → ℝ} (hη : MemLp η 2 (volumeOn (Q z (R / 2))))
    (φ : H10Function (Q z (R / 2)))
    (hφ : ∀ ψ : H10Function (Q z (R / 2)),
      σ * (∫ x in Q z (R / 2), vecDot (φ.grad x) (ψ.grad x)) =
        ∫ x in Q z (R / 2), η x * ψ.toFun x) :
    Real.sqrt (∫ x in Q z (R / 2), vecNormSq (φ.grad x)) ≤
      R * (σ⁻¹ * Real.sqrt (∫ x in Q z (R / 2), η x ^ 2)) := by
  have hd : (1 : ℝ) ≤ d := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hc : (1 : ℝ) ≤ (d : ℝ) * Real.pi ^ 2 := by
    have hπ : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
    exact one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hπ)
  have hB : 0 ≤ ∫ x in Q z (R / 2), η x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h := cube_dirichlet_poisson_integral_grad_le z hR hσ hη φ hφ
  have h' : (∫ x in Q z (R / 2), vecNormSq (φ.grad x)) ≤
      (R * σ⁻¹) ^ 2 * ∫ x in Q z (R / 2), η x ^ 2 := by
    refine h.trans ?_
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) hB)
    exact div_le_self (sq_nonneg _) hc
  refine (Real.sqrt_le_sqrt h').trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hR.le (inv_nonneg.mpr hσ.le)),
    mul_assoc]

/-- Section 11 form: the Hessian and the scaled gradient of the cube Dirichlet
solution of `-σ Δφ = η` are bounded together by `2 σ⁻¹ ‖η‖₂`. -/
theorem exists_cube_dirichlet_poisson_hessian_gradient_bound [NeZero d] (z : Vec d)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) {η : Vec d → ℝ}
    (hη : MemLp η 2 (volumeOn (Q z (R / 2)))) (φ : H10Function (Q z (R / 2)))
    (hφ : ∀ ψ : H10Function (Q z (R / 2)),
      σ * (∫ x in Q z (R / 2), vecDot (φ.grad x) (ψ.grad x)) =
        ∫ x in Q z (R / 2), η x * ψ.toFun x) :
    ∃ H : Vec d → Mat d,
      (∀ i j, HasWeakPartialDerivOn (Q z (R / 2)) j (fun x => φ.grad x i)
        (fun x => H x i j)) ∧
      (∀ i j, MemLp (fun x => H x i j) 2 (volumeOn (Q z (R / 2)))) ∧
      Real.sqrt (∑ i, ∑ j, ∫ x in Q z (R / 2), H x i j ^ 2) +
          R⁻¹ * Real.sqrt (∫ x in Q z (R / 2), vecNormSq (φ.grad x)) ≤
        2 * (σ⁻¹ * Real.sqrt (∫ x in Q z (R / 2), η x ^ 2)) := by
  obtain ⟨H, hw, hm, heq⟩ := exists_cube_dirichlet_poisson_hessian_eq z hR hσ hη φ hφ
  refine ⟨H, hw, hm, ?_⟩
  have hH : Real.sqrt (∑ i, ∑ j, ∫ x in Q z (R / 2), H x i j ^ 2) =
      σ⁻¹ * Real.sqrt (∫ x in Q z (R / 2), η x ^ 2) := by
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hσ.le)]
  have hg := mul_le_mul_of_nonneg_left (sqrt_grad_le z hR hσ hη φ hφ) (inv_nonneg.mpr hR.le)
  rw [inv_mul_cancel_left₀ hR.ne'] at hg
  rw [hH, two_mul]
  exact add_le_add le_rfl hg

/-- Section 15 form: for `σ ≥ 1/2` the Hessian has norm at most `2 ‖η‖₂`, and the
gradient norm is at most `R ‖η‖₂`. -/
theorem exists_cube_dirichlet_poisson_endgame_bounds [NeZero d] (z : Vec d)
    {R σ : ℝ} (hR : 0 < R) (hσ : 1 / 2 ≤ σ) {η : Vec d → ℝ}
    (hη : MemLp η 2 (volumeOn (Q z (R / 2)))) (φ : H10Function (Q z (R / 2)))
    (hφ : ∀ ψ : H10Function (Q z (R / 2)),
      σ * (∫ x in Q z (R / 2), vecDot (φ.grad x) (ψ.grad x)) =
        ∫ x in Q z (R / 2), η x * ψ.toFun x) :
    ∃ H : Vec d → Mat d,
      (∀ i j, HasWeakPartialDerivOn (Q z (R / 2)) j (fun x => φ.grad x i)
        (fun x => H x i j)) ∧
      (∀ i j, MemLp (fun x => H x i j) 2 (volumeOn (Q z (R / 2)))) ∧
      Real.sqrt (∑ i, ∑ j, ∫ x in Q z (R / 2), H x i j ^ 2) ≤
        2 * Real.sqrt (∫ x in Q z (R / 2), η x ^ 2) ∧
      Real.sqrt (∫ x in Q z (R / 2), vecNormSq (φ.grad x)) ≤
        R * Real.sqrt (∫ x in Q z (R / 2), η x ^ 2) := by
  have hσ0 : 0 < σ := lt_of_lt_of_le (by norm_num) hσ
  have hinv : σ⁻¹ ≤ 2 := (inv_le_comm₀ hσ0 two_pos).mpr (by linarith only [hσ])
  obtain ⟨H, hw, hm, heq⟩ := exists_cube_dirichlet_poisson_hessian_eq z hR hσ0 hη φ hφ
  refine ⟨H, hw, hm, ?_, ?_⟩
  · rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hσ0.le)]
    exact mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _)
  · have hB : 0 ≤ ∫ x in Q z (R / 2), η x ^ 2 := integral_nonneg fun x => sq_nonneg _
    have hd : (1 : ℝ) ≤ d := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have hc : (4 : ℝ) ≤ (d : ℝ) * Real.pi ^ 2 := by
      have hπ : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have h4 : (4 : ℝ) ≤ Real.pi ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ zero_le_two hπ 2
      exact h4.trans (le_mul_of_one_le_left (sq_nonneg _) hd)
    have h := cube_dirichlet_poisson_integral_grad_le z hR hσ0 hη φ hφ
    have h' : (∫ x in Q z (R / 2), vecNormSq (φ.grad x)) ≤
        R ^ 2 * ∫ x in Q z (R / 2), η x ^ 2 := by
      refine h.trans ?_
      have hσ2 : σ⁻¹ ^ 2 ≤ 4 := by
        calc σ⁻¹ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hσ0.le) hinv 2
          _ = 4 := by norm_num
      calc R ^ 2 / ((d : ℝ) * Real.pi ^ 2) * (σ⁻¹ ^ 2 * ∫ x in Q z (R / 2), η x ^ 2)
          ≤ R ^ 2 / 4 * (4 * ∫ x in Q z (R / 2), η x ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hc)
              (mul_le_mul_of_nonneg_right hσ2 hB) (mul_nonneg (sq_nonneg _) hB)
              (div_nonneg (sq_nonneg _) (by norm_num))
        _ = _ := by ring
    refine (Real.sqrt_le_sqrt h').trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le]

private theorem eLpNorm_two_eq_sqrt {μ : Measure (Vec d)} {g : Vec d → ℝ}
    (hg : MemLp g 2 μ) : eLpNorm g 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, g x ^ 2 ∂μ)) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs, one_div]

/-- Section 15: `‖∇φ‖_{L²(E)} ≤ C(d) |E|^{1/d} σ⁻¹ ‖η‖₂` for the cube Dirichlet
solution of `-σ Δφ = η` and every measurable subset `E` of the cube. -/
theorem exists_cube_dirichlet_poisson_gradient_subset_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R σ : ℝ}, 0 < R → 0 < σ →
      ∀ {η : Vec d → ℝ}, MemLp η 2 (volumeOn (Q z (R / 2))) →
      ∀ φ : H10Function (Q z (R / 2)),
      (∀ ψ : H10Function (Q z (R / 2)),
        σ * (∫ x in Q z (R / 2), vecDot (φ.grad x) (ψ.grad x)) =
          ∫ x in Q z (R / 2), η x * ψ.toFun x) →
      ∀ E : Set (Vec d), MeasurableSet E → E ⊆ Q z (R / 2) →
        Real.sqrt (∫ x in E, vecNormSq (φ.grad x)) ≤
          C * (volume E).toReal ^ (1 / (d : ℝ)) *
            (σ⁻¹ * Real.sqrt (∫ x in Q z (R / 2), η x ^ 2)) := by
  obtain ⟨C, hC, hS⟩ := exists_cube_sobolev_two d hd
  have : NeZero d := ⟨by omega⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨Real.sqrt d * (C + 1), mul_nonneg (Real.sqrt_nonneg _) (by linarith),
    fun z {R σ} hR hσ {η} hη φ hφ E hE hEU => ?_⟩
  let U := Q z (R / 2)
  let μ := volumeOn U
  let N : ℝ := σ⁻¹ * Real.sqrt (∫ x in U, η x ^ 2)
  have hN : 0 ≤ N := mul_nonneg (inv_nonneg.mpr hσ.le) (Real.sqrt_nonneg _)
  obtain ⟨H, hw, hm, heq⟩ := exists_cube_dirichlet_poisson_hessian_eq z hR hσ hη φ hφ
  have hfin : volume E ≠ ⊤ := ((measure_mono hEU).trans_lt
    (isOpenBoundedConvexDomain_openCube z R).isBoundedDomain.isBounded.measure_lt_top).ne
  let m : ℝ := (volume E).toReal ^ (1 / (d : ℝ))
  have hm0 : 0 ≤ m := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hrestrict : (volume.restrict E : Measure (Vec d)) = μ.restrict E :=
    (Measure.restrict_restrict_of_subset hEU).symm
  have hcomp (i : Fin d) :
      (∫ x in E, φ.grad x i ^ 2) ≤ ((C + 1) * N * m) ^ 2 := by
    have hHi : GradMemL2On U fun x => H x i := fun j => hm i j
    let g : H1Function U :=
      { toFun := fun x => φ.grad x i
        grad := fun x => H x i
        memL2 := φ.gradMemL2 i
        gradMemL2 := hHi
        hasWeakGradient := fun j => hw i j }
    have hGn : eLpNorm (fun x => vecEuclideanNorm (H x i)) 2 μ ≤ ENNReal.ofReal N := by
      have hmem : MemLp (fun x => vecEuclideanNorm (H x i)) 2 μ := by
        have h := (gradMemLpOn_iff_memLp_toHilbertVecField.mp hHi).norm
        refine h.congr_norm ?_ (Eventually.of_forall fun x => ?_)
        · refine h.aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
          exact (norm_toHilbertVecField_apply _ x)
        · rw [norm_toHilbertVecField_apply]
      rw [eLpNorm_two_eq_sqrt hmem]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (∫ x, vecEuclideanNorm (H x i) ^ 2 ∂μ) = ∑ j, ∫ x in U, H x i j ^ 2 := by
        change _ = ∑ j, ∫ x, H x i j ^ 2 ∂μ
        rw [← integral_finsetSum _ fun j _ => (hm i j).integrable_sq]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change vecEuclideanNorm (H x i) ^ 2 = ∑ j, H x i j ^ 2
        rw [vecEuclideanNorm_sq]
        change ∑ j, H x i j * H x i j = ∑ j, H x i j ^ 2
        exact Finset.sum_congr rfl fun j _ => (sq (H x i j)).symm
      have hle : (∑ j, ∫ x in U, H x i j ^ 2) ≤ σ⁻¹ ^ 2 * ∫ x in U, η x ^ 2 := by
        rw [← heq]
        exact Finset.single_le_sum (f := fun i => ∑ j, ∫ x in U, H x i j ^ 2)
          (fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _)
          (Finset.mem_univ i)
      rw [hsq]
      refine (Real.sqrt_le_sqrt hle).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hσ.le)]
    have hVn : eLpNorm (fun x => φ.grad x i) 2 μ ≤ ENNReal.ofReal (R * N) := by
      rw [eLpNorm_two_eq_sqrt (φ.gradMemL2 i)]
      refine ENNReal.ofReal_le_ofReal
        (le_trans (Real.sqrt_le_sqrt ?_) (sqrt_grad_le z hR hσ hη φ hφ))
      have hint : Integrable (fun x => vecNormSq (φ.grad x)) μ := by
        have h := integrable_finsetSum Finset.univ fun j _ => (φ.gradMemL2 j).integrable_sq
        refine h.congr (Eventually.of_forall fun x => ?_)
        exact Finset.sum_congr rfl fun j _ => sq _
      refine integral_mono (φ.gradMemL2 i).integrable_sq hint fun x => ?_
      change φ.grad x i ^ 2 ≤ ∑ j, φ.grad x j * φ.grad x j
      rw [sq]
      exact Finset.single_le_sum (f := fun j => φ.grad x j * φ.grad x j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    have hsob : eLpNorm (fun x => φ.grad x i) (ENNReal.ofReal (sobolevConjugate d 2)) μ ≤
        ENNReal.ofReal ((C + 1) * N) := by
      refine (hS z hR g).trans ?_
      refine (add_le_add (mul_le_mul_right hGn _) (mul_le_mul_right hVn _)).trans_eq ?_
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le),
        inv_mul_cancel_left₀ hR.ne', ← ENNReal.ofReal_add (mul_nonneg hC hN) hN]
      congr 1
      ring
    have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate d 2) := by
      rw [← ENNReal.ofReal_ofNat 2]
      refine ENNReal.ofReal_le_ofReal ?_
      change 2 ≤ (d : ℝ) * 2 / ((d : ℝ) - 2)
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hEmem : MemLp (fun x => φ.grad x i) 2 (volume.restrict E) := by
      rw [hrestrict]
      exact (φ.gradMemL2 i).restrict E
    have hholder : eLpNorm (fun x => φ.grad x i) 2 (volume.restrict E) ≤
        ENNReal.ofReal ((C + 1) * N * m) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict E) h2q
        hEmem.aestronglyMeasurable
      have hexp : (1 / (2 : ℝ≥0∞).toReal -
          1 / (ENNReal.ofReal (sobolevConjugate d 2)).toReal : ℝ) = 1 / (d : ℝ) := by
        rw [ENNReal.toReal_ofReal (sobolevConjugate_pos two_pos (by linarith)).le,
          ENNReal.toReal_ofNat]
        change 1 / 2 - 1 / ((d : ℝ) * 2 / ((d : ℝ) - 2)) = 1 / (d : ℝ)
        have h1 : (d : ℝ) ≠ 0 := by positivity
        have h2 : (d : ℝ) - 2 ≠ 0 := by linarith
        field_simp
        ring
      rw [hexp, Measure.restrict_apply_univ] at h
      refine h.trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (by linarith) hN)]
      refine mul_le_mul ?_ (le_of_eq ?_) bot_le bot_le
      · refine le_trans ?_ hsob
        rw [hrestrict]
        exact eLpNorm_restrict_le _ _ _ _
      · change volume E ^ (1 / (d : ℝ)) = ENNReal.ofReal ((volume E).toReal ^ (1 / (d : ℝ)))
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal hfin]
    rw [eLpNorm_two_eq_sqrt hEmem] at hholder
    have h0 : 0 ≤ (C + 1) * N * m := mul_nonneg (mul_nonneg (by linarith) hN) hm0
    exact (Real.sqrt_le_left h0).mp ((ENNReal.ofReal_le_ofReal_iff h0).mp hholder)
  have hEint (i : Fin d) : Integrable (fun x => φ.grad x i ^ 2) (volume.restrict E) := by
    rw [hrestrict]
    exact ((φ.gradMemL2 i).restrict E).integrable_sq
  have hsum : (∫ x in E, vecNormSq (φ.grad x)) = ∑ i, ∫ x in E, φ.grad x i ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => hEint i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ∑ i, φ.grad x i * φ.grad x i = ∑ i, φ.grad x i ^ 2
    exact Finset.sum_congr rfl fun i _ => (sq (φ.grad x i)).symm
  have h0 : 0 ≤ Real.sqrt d * (C + 1) * m * N :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) hm0) hN
  refine (Real.sqrt_le_left h0).mpr ?_
  rw [hsum]
  refine (Finset.sum_le_sum fun i _ => hcomp i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have h : (Real.sqrt d * (C + 1) * m * N) ^ 2 = (d : ℝ) * ((C + 1) * N * m) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, hsq]
    ring
  exact h.symm

end IsotropicDrift.Foundations.NewtonForms
