/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.LocalBounds

/-! # Norms of the truncated Newton gradient

Section 10 of an earlier version and Section 9 of an earlier version. The derivative
is compactly supported by the shell identity. A scale-normalized bound
on the mollifier controls the regular part of the gradient.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE PDE.NewtonRepresentation

noncomputable section

variable {d : ℕ}

private theorem newtonKernel_convolution_abs_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S A : ℝ}, 0 < S → 0 ≤ A → ∀ {φ : Vec d → ℝ},
      Continuous φ → HasCompactSupport φ →
      (∀ y ∉ euclideanBall 0 S, φ y = 0) →
      (∀ y, |φ y| ≤ A * S ^ (-(d : ℝ))) →
      ∀ x : Vec d, vecEuclideanNorm x ≤ S → ∀ i : Fin d,
      |∫ y, newtonKernel (x - y) i * φ y| ≤ C * A * S ^ (1 - (d : ℝ)) := by
  obtain ⟨Cn, hCn, hn⟩ := eLpNorm_le_of_newton_profile (by omega : 2 ≤ d) (q := 1) one_pos (by simp)
  refine ⟨Cn * newtonConst d * 2, by positivity [newtonConst_nonneg (d := d)],
    fun {S A} hS hA {φ} hφ hφc hsupp hφb x hx i => ?_⟩
  let B := euclideanBall (0 : Vec d) S
  let E : Vec d → ℝ := fun y => newtonKernel (x - y) i
  have hB : MeasurableSet B := measurableSet_euclideanBall _ _
  have hsubset : B ⊆ euclideanBall x (2 * S) := by
    intro y hy
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2 * S)]
    have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hS).mp hy
    rw [sub_zero] at hy'
    have htri := vecEuclideanNorm_add_le y (-x)
    rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at htri
    linarith
  have hm : Measurable E :=
    ((measurable_pi_apply i).comp measurable_newtonKernel).comp (measurable_const.sub measurable_id)
  have hE := hn x (by positivity : 0 < 2 * S) (newtonConst_nonneg (d := d)) hB hsubset hm
    (fun y _ _ => by
      rw [vecEuclideanNorm_sub_comm y x]
      exact (abs_apply_le_vecEuclideanNorm _ i).trans (vecEuclideanNorm_newtonKernel_le (x - y)))
  simp only [ENNReal.ofReal_one, div_one, sub_add_cancel, Real.rpow_one] at hE
  have he : IntegrableOn E B := memLp_one_iff_integrable.mp (hE.trans_lt ENNReal.ofReal_lt_top)
  rw [eLpNorm_one_eq_lintegral_enorm he.aestronglyMeasurable] at hE
  simp_rw [Real.enorm_eq_ofReal_abs] at hE
  rw [← ofReal_integral_eq_lintegral_ofReal he.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)] at hE
  have hEb : (∫ y in B, |E y|) ≤ Cn * newtonConst d * (2 * S) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity [newtonConst_nonneg (d := d)])).mp hE
  have hpair : Integrable (fun y => E y * φ y) :=
    integrable_newtonKernel_apply_mul (by omega) hφ hφc i x
  have heq : (∫ y, E y * φ y) = ∫ y in B, E y * φ y := by
    rw [← integral_indicator hB]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        change E y * φ y = 0
        rw [hsupp y hy, mul_zero]
  have hcoeff : 0 ≤ A * S ^ (-(d : ℝ)) := mul_nonneg hA (Real.rpow_nonneg hS.le _)
  rw [heq]
  calc
    _ ≤ ∫ y in B, |E y * φ y| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict B) (fun y => E y * φ y)
    _ ≤ ∫ y in B, (A * S ^ (-(d : ℝ))) * |E y| := by
      refine integral_mono hpair.integrableOn.abs (he.abs.const_mul _) fun y => ?_
      rw [abs_mul, mul_comm |E y| |φ y|]
      exact mul_le_mul_of_nonneg_right (hφb y) (abs_nonneg _)
    _ ≤ (A * S ^ (-(d : ℝ))) * (Cn * newtonConst d * (2 * S)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hEb hcoeff
    _ = _ := by
      rw [show 1 - (d : ℝ) = -d + 1 by ring, Real.rpow_add_one hS.ne' (-(d : ℝ))]
      ring

private theorem euclideanCoordDeriv_truncated_eq_zero_outside (hd : 3 ≤ d) {P : ℝ → ℝ}
    (hP : Continuous P) {S : ℝ} (hS : 0 < S) (hzero : ∀ t, S ^ 2 ≤ t → P t = 0)
    (hnorm : ∫ y : Vec d, P (vecNormSq y) = 1) {x : Vec d}
    (hx : x ∉ euclideanClosedBall 0 S) (i : Fin d) :
    euclideanCoordDeriv i (truncatedFundamental (fun y : Vec d => P (vecNormSq y))) x = 0 := by
  have hs := tsupport_truncatedFundamental_subset hd hP hS hzero hnorm
  have hev : truncatedFundamental (fun y : Vec d => P (vecNormSq y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_euclideanClosedBall (0 : Vec d) S).isOpen_compl.mem_nhds hx]
      with y hy
    exact image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
  unfold euclideanCoordDeriv
  rw [hev.fderiv_eq]
  simp

/-- The compactly supported truncated gradient has the manuscript's (S^{1-d+d/q})
bound for subcritical exponents. The parameter (A) controls the dimensionless
supremum of the mollifier. At (q=1) the bound is linear in (S). -/
theorem eLpNorm_truncatedFundamental_deriv_le (hd : 3 ≤ d) {q : ℝ} (hq : 0 < q)
    (hsub : ((d : ℝ) - 1) * q < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S A : ℝ}, 0 < S → 0 ≤ A → ∀ {P : ℝ → ℝ}, Continuous P →
      (∀ t, S ^ 2 ≤ t → P t = 0) → (∫ y : Vec d, P (vecNormSq y) = 1) →
      ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec d => P (vecNormSq y)) →
      (∀ y : Vec d, |P (vecNormSq y)| ≤ A * S ^ (-(d : ℝ))) → ∀ i : Fin d,
      eLpNorm (euclideanCoordDeriv i (truncatedFundamental (fun y : Vec d => P (vecNormSq y))))
        (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (C * (1 + A) * S ^ (1 - (d : ℝ) + (d : ℝ) / q)) := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  obtain ⟨Cb, hCb, hb⟩ := newtonKernel_convolution_abs_le (d := d) hd
  obtain ⟨Cn, hCn, hn⟩ := eLpNorm_le_of_newton_profile (by omega : 2 ≤ d) hq hsub
  let e := 1 - (d : ℝ) + (d : ℝ) / q
  let C := Cn * (newtonConst d + Cb) * (2 : ℝ) ^ e
  refine ⟨C, by dsimp [C]; positivity [newtonConst_nonneg (d := d)],
    fun {S A} hS hA {P} hP hzero hnorm hφ hsup i => ?_⟩
  let φ : Vec d → ℝ := fun y => P (vecNormSq y)
  let f := euclideanCoordDeriv i (truncatedFundamental φ)
  let B := euclideanClosedBall (0 : Vec d) S
  have hzero' : ∀ y ∉ euclideanBall (0 : Vec d) S, φ y = 0 := by
    intro y hy
    apply hzero
    change ¬ vecNormSq (y - 0) < S ^ 2 at hy
    simpa only [sub_zero, not_lt] using hy
  have hφc : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_euclideanClosedBall 0 hS.le) (fun y hy => hzero' y ?_)
    intro hy'
    exact hy ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mpr
      ((mem_euclideanBall_iff_vecEuclideanNorm_lt hS).mp hy').le)
  have hsupp : Function.support f ⊆ B := by
    intro x hx
    by_contra hy
    exact hx (euclideanCoordDeriv_truncated_eq_zero_outside hd hP hS hzero hnorm hy i)
  have hmeas : Measurable f := measurable_fderiv_apply_const ℝ _ _
  have hS' : 0 < 2 * S := by positivity
  have hsub' : B ⊆ euclideanBall (0 : Vec d) (2 * S) := by
    intro y hy
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hS']
    have hy' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mp hy
    linarith
  have hcoeff : 0 ≤ newtonConst d + Cb * A :=
    add_nonneg newtonConst_nonneg (mul_nonneg hCb hA)
  have h := hn (0 : Vec d) hS' hcoeff (isClosed_euclideanClosedBall _ _).measurableSet
    hsub' hmeas (fun y hy hy0 => by
      have hyr := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mp hy
      simp only [sub_zero] at hyr ⊢
      have hpos := vecEuclideanNorm_pos_iff.mpr hy0
      change |euclideanCoordDeriv i (truncatedFundamental φ) y| ≤ _
      rw [euclideanCoordDeriv_truncatedFundamental hd hφ hφc i hy0]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, add_mul]
      refine add_le_add
        ((abs_apply_le_vecEuclideanNorm _ _).trans (vecEuclideanNorm_newtonKernel_le _)) ?_
      refine (hb hS hA hφ.continuous hφc hzero' hsup y hyr i).trans ?_
      have hR := Real.rpow_le_rpow_of_nonpos hpos hyr (by linarith : 1 - (d : ℝ) ≤ 0)
      exact mul_le_mul_of_nonneg_left hR (mul_nonneg hCb hA))
  rw [eLpNorm_restrict_eq_of_support_subset hmeas.aestronglyMeasurable hsupp] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  change Cn * (newtonConst d + Cb * A) * (2 * S) ^ e ≤ C * (1 + A) * S ^ e
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hS.le]
  have h₁ : newtonConst d + Cb * A ≤ (newtonConst d + Cb) * (1 + A) := by
    nlinarith [newtonConst_nonneg (d := d), mul_nonneg (newtonConst_nonneg (d := d)) hA]
  calc
    _ = (Cn * (2 : ℝ) ^ e * S ^ e) * (newtonConst d + Cb * A) := by ring
    _ ≤ (Cn * (2 : ℝ) ^ e * S ^ e) * ((newtonConst d + Cb) * (1 + A)) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by dsimp [C]; ring

end

end IsotropicDrift.Foundations.NewtonGreen
