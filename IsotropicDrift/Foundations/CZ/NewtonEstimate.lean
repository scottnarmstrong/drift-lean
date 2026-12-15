/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.NewtonSmooth
public import IsotropicDrift.Foundations.CZ.WholeSpace
import CZStatements.WeakType.NewtonRepresentation
import PDEFoundation.Analysis.Newtonian.WeakType.EnergyWeak
import PDEFoundation.Analysis.Newtonian.WeakType.EnergyFinal

/-! # Strong-type bound on smooth truncated Newton potentials

Section 8 of an earlier version. The mollifier has unit mass,
so the divergence datum of the truncated potential costs at most twice
the Lᵖ norm of the original datum.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Convolution

namespace IsotropicDrift.Foundations.CZ

open PDE NewtonGreen

noncomputable section

variable {d : ℕ}

private theorem classicalGradient_test_eq_zero {U : Set (Vec d)} (φ : WeakTestFunction U)
    {x : Vec d} (hx : x ∉ U) : classicalGradient φ.toFun x = 0 := by
  funext j
  by_contra hj
  exact hx (φ.tsupport_subset (support_euclideanCoordDeriv_subset_tsupport j _ hj))

private theorem weak_newton_on_ball (hd : 0 < d) {G : Vec d → Vec d}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    {R : ℝ} (w : H1Function (euclideanBall 0 R))
    (hgrad : w.grad = classicalGradient (newtonPotential G)) :
    IsWeakDivergenceFormSolutionOn (fun _ => (1 : Mat d)) (euclideanBall 0 R) w 0 (-G) := by
  have hm : ∀ x, matVecMul (1 : Mat d) (w.grad x) = w.grad x := fun x =>
    Matrix.one_mulVec (w.grad x)
  have hG2 : MemVectorL2On (euclideanBall 0 R) (-G) := fun j =>
    ((((continuous_apply j).comp hG.continuous).neg.memLp_of_hasCompactSupport
      (hasCompactSupport_apply hGc j).neg) :
      MemLp (fun x => -(G x j)) 2 volume).restrict _
  have hdata : DivergenceFormL2DataOn (fun _ => (1 : Mat d)) (euclideanBall 0 R) w 0 (-G) := {
    flux_memL2 := by simp_rw [hm]; exact w.gradMemL2
    source_memL2 := MemLp.zero
    forcing_memL2 := hG2 }
  intro φ
  refine ⟨hdata.testable φ, ?_⟩
  simp only [hm]
  simp only [hgrad, Pi.zero_apply, zero_mul, integral_zero, zero_sub]
  have hL : (∫ x in euclideanBall (0 : Vec d) R,
      vecDot (classicalGradient (newtonPotential G) x) (φ.grad x)) =
    ∫ x, vecDot (classicalGradient (newtonPotential G) x) (φ.grad x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change vecDot _ (classicalGradient φ.toFun x) = 0
    rw [classicalGradient_test_eq_zero φ hx]
    simp [vecDot]
  have hR : (∫ x in euclideanBall (0 : Vec d) R, vecDot ((-G) x) (φ.grad x)) =
    ∫ x, vecDot ((-G) x) (φ.grad x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change vecDot _ (classicalGradient φ.toFun x) = 0
    rw [classicalGradient_test_eq_zero φ hx]
    simp [vecDot]
  rw [hL, hR, ← integral_neg]
  have hN := PDE.NewtonWeakType.integral_vecDot_gradient_newtonPotential hd
    (eq_newtonPotential_of_laplacian_eq_div d hd) hG hGc φ.contDiff φ.hasCompactSupport
  refine hN.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
  rfl

private theorem eLpNorm_radialMollifier_one {S : ℝ} (hS : 0 < S) :
    eLpNorm (radialMollifier (d := d) S) 1 volume = 1 := by
  have hφ : Integrable (radialMollifier (d := d) S) volume :=
    (contDiff_radialMollifier d S).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_radialMollifier d hS)
  rw [eLpNorm_one_eq_lintegral_enorm hφ.aestronglyMeasurable]
  simp_rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (radialMollifier_nonneg hS _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hφ (Eventually.of_forall (radialMollifier_nonneg hS)),
    integral_radialMollifier d hS, ENNReal.ofReal_one]

private theorem euclidean_eLpNorm_two {F : Vec d → Vec d} (hF : Continuous F) :
    eLpNorm (fun x => vecEuclideanNorm (F x)) 2 volume =
      (∫⁻ x, ENNReal.ofReal (vecNormSq (F x))) ^ (1 / 2 : ℝ) := by
  have hm : AEStronglyMeasurable (fun x => vecEuclideanNorm (F x)) volume :=
    (continuous_vecEuclideanNorm.comp hF).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr
  intro x
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (vecEuclideanNorm_nonneg _) (by norm_num),
    Real.rpow_two, vecEuclideanNorm_sq]

/-- The order-zero Newton operator on smooth compactly supported data has a
scale-independent Euclidean gradient bound for every finite p at least two. -/
theorem exists_eLpNorm_smooth_truncated_newton_second_derivative_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {S p : ℝ}, 0 < S → 2 ≤ p →
      ∀ (i : Fin d) {F : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
        let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
        let H := K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
        eLpNorm (fun x => vecEuclideanNorm (classicalGradient H x)) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * p) * eLpNorm F (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hbound⟩ := exists_whole_space_laplacian_gradient_bound d (by omega)
  refine ⟨2 * C, by linarith, fun {S p} hS hp i {F} hF hFc => ?_⟩
  let φ := radialMollifier (d := d) S
  let K := euclideanCoordDeriv i (truncatedFundamental φ)
  let H := K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  let Fφ := φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F
  let G : Vec d → Vec d := fun x => (Fφ x - F x) • basisVec i
  obtain ⟨hH, hHc⟩ := smooth_compact_truncated_newton_convolution hd hS i hF hFc
  have hHe : H = newtonPotential G := truncated_newton_convolution_eq_newtonPotential hd hS i hF hFc
  have hφ := (contDiff_radialMollifier d S).continuous
  have hφc := hasCompactSupport_radialMollifier d hS
  have hFφ : ContDiff ℝ (⊤ : ℕ∞) Fφ :=
    hFc.contDiff_convolution_right _ hφ.locallyIntegrable hF
  have hFφc : HasCompactSupport Fφ := hφc.convolution _ hFc
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := (hFφ.sub hF).smul contDiff_const
  have hGc : HasCompactSupport G := (hFφc.sub hFc).smul_right
  have hGnorm (x : Vec d) : vecEuclideanNorm ((-G) x) = ‖(Fφ - F) x‖ := by
    change vecEuclideanNorm (-(G x)) = _
    rw [vecEuclideanNorm_neg]
    change vecEuclideanNorm ((Fφ x - F x) • basisVec i) = _
    rw [vecEuclideanNorm_smul, vecEuclideanNorm_basisVec, mul_one]
    rfl
  have hp₁ : 1 ≤ p := by linarith
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₁
  have hFφn : eLpNorm Fφ (ENNReal.ofReal p) volume ≤ eLpNorm F (ENNReal.ofReal p) volume := by
    have he : Fφ = φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F := by
      rfl
    rw [he]
    simpa only [eLpNorm_radialMollifier_one hS, one_mul] using
      Potentials.eLpNorm_convolution_le_one hp₁
        (hφ.integrable_of_hasCompactSupport hφc) hF.continuous.aestronglyMeasurable
  have hGn : eLpNorm (fun x => vecEuclideanNorm ((-G) x)) (ENNReal.ofReal p) volume ≤
      2 * eLpNorm F (ENNReal.ofReal p) volume := by
    have hsub : AEStronglyMeasurable (Fφ - F) volume :=
      hFφ.continuous.aestronglyMeasurable.sub hF.continuous.aestronglyMeasurable
    rw [show (fun x => vecEuclideanNorm ((-G) x)) = fun x => ‖(Fφ - F) x‖ from funext hGnorm,
      eLpNorm_norm _ hsub]
    calc
      _ ≤ eLpNorm Fφ (ENNReal.ofReal p) volume + eLpNorm F (ENNReal.ofReal p) volume :=
        eLpNorm_sub_le hp'
      _ ≤ _ := by rw [two_mul]; exact add_le_add hFφn le_rfl
  have hb : eLpNorm (fun x => vecEuclideanNorm (classicalGradient H x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * p) *
        eLpNorm (fun x => vecEuclideanNorm ((-G) x)) (ENNReal.ofReal p) volume := by
    rcases eq_or_lt_of_le hp with he | hp'
    · subst p
      have hH₁ : ContDiff ℝ 1 H := hH.of_le (by simp)
      have hb₂ := PDE.NewtonWeakType.lintegral_gradient_newtonPotential_sq_le' (by omega : 0 < d) hG hGc
      rw [← hHe] at hb₂
      have hle : (1 : ENNReal) ≤ ENNReal.ofReal (C * 2) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      simp only [ENNReal.ofReal_ofNat]
      calc
        _ ≤ eLpNorm (fun x => vecEuclideanNorm (G x)) 2 volume := by
          rw [euclidean_eLpNorm_two hH₁.continuous_classicalGradient, euclidean_eLpNorm_two hG.continuous]
          exact ENNReal.rpow_le_rpow hb₂ (by norm_num)
        _ ≤ _ := by
          simp only [Pi.neg_apply, vecEuclideanNorm_neg]
          exact (one_mul _).symm.le.trans (mul_le_mul_left hle _)
    · exact hbound hp' hH hHc hG.continuous.neg hGc.neg (fun R _ w _ hw => by
        rw [hHe] at hw
        exact weak_newton_on_ball (by omega) hG hGc w hw)
  refine hb.trans ((mul_le_mul_right hGn _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * p)]
  congr 2
  ring

end

end IsotropicDrift.Foundations.CZ
