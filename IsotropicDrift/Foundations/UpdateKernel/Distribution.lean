/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Foundations.NewtonGreen.Distribution

/-! # Distributional Laplacian of the update kernel -/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.UpdateKernel

open PDE NewtonGreen

variable {d : ℕ}

private theorem construction_newtonKernel_eq (x : Vec d) :
    Construction.newtonKernel d x = fundamental x := by
  rw [fundamental_eq_radial, Construction.newtonKernel, newtonConst]
  have hball : eBall (0 : Vec d) 1 = euclideanBall 0 1 := by
    ext y
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).symm
  rw [hball]
  simp only [div_eq_mul_inv, one_mul, mul_inv]
  ring

/-- The two existing definitions of the truncated fundamental solution agree. -/
theorem gammaS_eq_truncatedFundamental (kit : Construction.Kit d) (S : ℝ) :
    Construction.gammaS kit S = truncatedFundamental (Construction.mollifierScaled kit.mollifier S) := by
  funext x
  simp only [Construction.gammaS, construction_newtonKernel_eq, truncatedFundamental, fundamentalPotential]

/-- Scaling the mollifier scales its support radius. -/
theorem mollifierScaled_eq_zero {Φ : Vec d → ℝ}
    (hΦ : Construction.MollifierSpec Φ) {S : ℝ} (hS : 0 < S) {x : Vec d}
    (hx : S ≤ vecEuclideanNorm x) :
    Construction.mollifierScaled Φ S x = 0 := by
  have hzero : Φ (S⁻¹ • x) = 0 := by
    by_contra hn
    have hm := hΦ.2.2.2 (subset_closure (show S⁻¹ • x ∈ Function.support Φ from hn))
    change vecEuclideanNorm (S⁻¹ • x - 0) < 1 at hm
    rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hS), inv_mul_lt_iff₀ hS] at hm
    exact (not_lt_of_ge hx) (by simpa only [mul_one] using hm)
  simp only [Construction.mollifierScaled, hzero, mul_zero]

/-- The scaled mollifier has compact support. -/
theorem hasCompactSupport_mollifierScaled {Φ : Vec d → ℝ}
    (hΦ : Construction.MollifierSpec Φ) {S : ℝ} (hS : 0 < S) :
    HasCompactSupport (Construction.mollifierScaled Φ S) := by
  refine HasCompactSupport.intro (isCompact_euclideanClosedBall 0 hS.le) (fun x hx => ?_)
  rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero, not_le] at hx
  exact mollifierScaled_eq_zero hΦ hS hx.le

private theorem integral_mollifierScaled {Φ : Vec d → ℝ}
    (hΦ : Construction.MollifierSpec Φ) {S : ℝ} (hS : 0 < S) :
    ∫ x, Construction.mollifierScaled Φ S x = 1 := by
  unfold Construction.mollifierScaled
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume Φ hS.le]
  have hdim : Module.finrank ℝ (Vec d) = d := by simp [Vec]
  rw [hdim, smul_eq_mul, hΦ.2.2.1, mul_one, Real.rpow_neg hS.le, Real.rpow_natCast]
  exact inv_mul_cancel₀ (pow_ne_zero _ hS.ne')

/-- Section 11. Newton's shell theorem confines the
update kernel to the closed ball at the mollification scale. -/
theorem exists_tsupport_gammaS_subset_smaller_ball (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S) :
    ∃ R : ℝ, 0 < R ∧ R < S ∧
      tsupport (Construction.gammaS kit S) ⊆ euclideanClosedBall 0 R := by
  let K := insert 0 (tsupport kit.mollifier)
  have hK : IsCompact K := by
    apply IsCompact.insert
    apply (isCompact_euclideanClosedBall (0 : Vec d) zero_le_one).of_isClosed_subset isClosed_closure
    intro x hx
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one).mpr
      (show vecEuclideanNorm (x - 0) < 1 from hΦ.2.2.2 hx).le
  obtain ⟨u, hu, huMax⟩ := hK.exists_isMaxOn (insert_nonempty _ _)
    continuous_vecEuclideanNorm.continuousOn
  have hu₁ : vecEuclideanNorm u < 1 := by
    rcases mem_insert_iff.mp hu with rfl | hu'
    · rw [vecEuclideanNorm_eq_zero_iff.mpr (show (0 : Vec d) = 0 from rfl)]
      exact one_pos
    · have h := hΦ.2.2.2 hu'
      change vecEuclideanNorm (u - 0) < 1 at h
      rwa [sub_zero] at h
  let R := S * ((vecEuclideanNorm u + 1) / 2)
  have hu₀ := vecEuclideanNorm_nonneg u
  have hR : 0 < R := mul_pos hS (by linarith)
  have hRS : R < S := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left
      (show (vecEuclideanNorm u + 1) / 2 < 1 by linarith) hS
  refine ⟨R, hR, hRS, ?_⟩
  let e : Vec d := basisVec (⟨0, by omega⟩ : Fin d)
  have he : vecEuclideanNorm e = 1 := vecEuclideanNorm_basisVec _
  let φ := Construction.mollifierScaled kit.mollifier S
  have hcont : Continuous φ := by
    unfold φ Construction.mollifierScaled
    exact continuous_const.mul (hΦ.1.continuous.comp (continuous_id.const_smul S⁻¹))
  let P : ℝ → ℝ := fun t => φ (Real.sqrt t • e)
  have hP : Continuous P := hcont.comp (Real.continuous_sqrt.smul continuous_const)
  have hnorm (t : ℝ) (ht : 0 ≤ t) : vecEuclideanNorm (Real.sqrt t • e) = Real.sqrt t := by
    rw [vecEuclideanNorm_smul, abs_of_nonneg (Real.sqrt_nonneg _), he, mul_one]
  have hprofile (x : Vec d) : P (vecNormSq x) = φ x := by
    unfold P φ Construction.mollifierScaled
    congr 1
    apply hΦ.2.1
    simp only [vecEuclideanNorm_smul, he, abs_of_nonneg (Real.sqrt_nonneg _), mul_one]
    rfl
  have hzero (t : ℝ) (ht : R ^ 2 ≤ t) : P t = 0 := by
    have hnorm' : vecEuclideanNorm (S⁻¹ • (Real.sqrt t • e)) = S⁻¹ * Real.sqrt t := by
      rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hS), hnorm t ((sq_nonneg R).trans ht)]
    have hp : kit.mollifier (S⁻¹ • (Real.sqrt t • e)) = 0 := by
      by_contra hn
      have hm := huMax (show S⁻¹ • (Real.sqrt t • e) ∈ K from
        mem_insert_of_mem _ (subset_closure (show _ ∈ Function.support kit.mollifier from hn)))
      change vecEuclideanNorm (S⁻¹ • (Real.sqrt t • e)) ≤ vecEuclideanNorm u at hm
      rw [hnorm'] at hm
      have hrt : R ≤ Real.sqrt t := by
        rw [← Real.sqrt_sq hR.le]
        exact Real.sqrt_le_sqrt ht
      have hmid : (vecEuclideanNorm u + 1) / 2 ≤ S⁻¹ * Real.sqrt t := by
        rw [le_inv_mul_iff₀ hS]
        exact hrt
      linarith only [hm, hmid, hu₁]
    simp only [P, φ, Construction.mollifierScaled, hp, mul_zero]
  rw [gammaS_eq_truncatedFundamental]
  change tsupport (truncatedFundamental φ) ⊆ _
  rw [← funext hprofile]
  exact tsupport_truncatedFundamental_subset hd hP hR hzero
    (by simpa only [hprofile] using integral_mollifierScaled hΦ hS)

/-- Section 11. The compact kernel is supported inside the scale ball. -/
theorem tsupport_gammaS_subset_ball (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S) :
    tsupport (Construction.gammaS kit S) ⊆ euclideanBall 0 S := by
  obtain ⟨R, hR, hRS, hsub⟩ := exists_tsupport_gammaS_subset_smaller_ball hd kit hΦ hS
  intro x hx
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hS).mpr
    (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mp (hsub hx)).trans_lt hRS)

/-- Section 11. The topological support lies in the closed scale ball. -/
theorem tsupport_gammaS_subset (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S) :
    tsupport (Construction.gammaS kit S) ⊆ euclideanClosedBall 0 S := by
  intro x hx
  exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mpr
    ((mem_euclideanBall_iff_vecEuclideanNorm_lt hS).mp
      (tsupport_gammaS_subset_ball hd kit hΦ hS hx)).le

/-- Section 11. The update kernel has negative
Laplacian equal to a unit point mass minus the scaled mollifier. -/
theorem integral_gammaS_neg_laplacian (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S)
    {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    (∫ x, Construction.gammaS kit S x * (-euclideanCoordLaplacian f x)) =
      f 0 - ∫ x, Construction.mollifierScaled kit.mollifier S x * f x := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (Construction.mollifierScaled kit.mollifier S) := by
    unfold Construction.mollifierScaled
    exact contDiff_const.mul (hΦ.1.comp (contDiff_id.const_smul S⁻¹))
  rw [gammaS_eq_truncatedFundamental]
  exact integral_truncatedFundamental_neg_laplacian hd hsmooth
    (hasCompactSupport_mollifierScaled hΦ hS) hf hfc

end IsotropicDrift.Foundations.UpdateKernel

end
