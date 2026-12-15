/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.UpdateKernel.Gradient
import IsotropicDrift.Foundations.NewtonGreen.LocalBounds

/-! # Pointwise Newtonian bound at the update scale -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UpdateKernel

open PDE PDE.NewtonRepresentation NewtonGreen

variable {d : ℕ}

/-- Section 11. A bound on each coordinate of the kernel gradient. -/
private theorem exists_abs_dGammaS_le (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ (i : Fin d) {x : Vec d}, x ≠ 0 →
      |Construction.dGammaS kit S x i| ≤ C * vecEuclideanNorm x ^ (1 - (d : ℝ)) := by
  obtain ⟨Cn, hCn, hn⟩ := eLpNorm_newtonKernel_ball (d := d) (by omega) (q := 1) one_pos (by simp)
  have hcs : HasCompactSupport kit.mollifier := by
    apply (isCompact_euclideanClosedBall (0 : Vec d) zero_le_one).of_isClosed_subset isClosed_closure
    intro y hy
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one).mpr
      (show vecEuclideanNorm (y - 0) < 1 from hΦ.2.2.2 hy).le
  obtain ⟨A, hA'⟩ := hΦ.1.continuous.abs.bounded_above_of_compact_support hcs.abs
  have hA : 0 ≤ A := (abs_nonneg _).trans (hA' 0)
  have hω : 0 ≤ newtonConst d := newtonConst_nonneg
  refine ⟨newtonConst d + A * (Cn * 2), add_nonneg hω (mul_nonneg hA (by positivity)),
    fun {S} hS i {x} hx => ?_⟩
  have hr : 0 < vecEuclideanNorm x := vecEuclideanNorm_pos_iff.mpr hx
  have hpow : 0 ≤ vecEuclideanNorm x ^ (1 - (d : ℝ)) := Real.rpow_nonneg hr.le _
  by_cases hxS : S < vecEuclideanNorm x
  · have h0 : Construction.dGammaS kit S x i = 0 := by
      have hx' : x ∉ euclideanClosedBall 0 S := by
        rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero]
        exact not_le.mpr hxS
      rw [dGammaS_eq_zero_off_ball hd kit hΦ hS hx', Pi.zero_apply]
    rw [h0, abs_zero]
    exact mul_nonneg (add_nonneg hω (mul_nonneg hA (by positivity))) hpow
  rw [not_lt] at hxS
  let φ := Construction.mollifierScaled kit.mollifier S
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) φ := by
    unfold φ Construction.mollifierScaled
    exact contDiff_const.mul (hΦ.1.comp (contDiff_id.const_smul S⁻¹))
  have hφ (y : Vec d) : |φ y| ≤ A * S ^ (-(d : ℝ)) := by
    unfold φ Construction.mollifierScaled
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hS.le _), mul_comm]
    have hb := hA' (S⁻¹ • y)
    rw [Real.norm_eq_abs, abs_abs] at hb
    exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hS.le _)
  change |euclideanCoordDeriv i (Construction.gammaS kit S) x| ≤ _
  rw [gammaS_eq_truncatedFundamental, euclideanCoordDeriv_truncatedFundamental hd hsmooth
    (hasCompactSupport_mollifierScaled hΦ hS) i hx, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]
    exact (abs_apply_le_vecEuclideanNorm _ _).trans (vecEuclideanNorm_newtonKernel_le x)
  let B := euclideanBall x (2 * S)
  let E : Vec d → ℝ := fun y => vecEuclideanNorm (newtonKernel (y - x))
  have hE := hn x (2 * S) (by positivity)
  simp only [ENNReal.ofReal_one, div_one, sub_add_cancel, Real.rpow_one] at hE
  have hEm : AEStronglyMeasurable E (volume.restrict B) :=
    (measurable_vecEuclideanNorm.comp
      (measurable_newtonKernel.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  have hEi : IntegrableOn E B :=
    memLp_one_iff_integrable.mp (hE.trans_lt ENNReal.ofReal_lt_top)
  have hEb : (∫ y in B, E y) ≤ Cn * (2 * S) := by
    rw [eLpNorm_one_eq_lintegral_enorm hEm] at hE
    have hen (y : Vec d) : ‖E y‖ₑ = ENNReal.ofReal (E y) :=
      Real.enorm_of_nonneg (vecEuclideanNorm_nonneg _)
    simp_rw [hen] at hE
    rw [← ofReal_integral_eq_lintegral_ofReal hEi
      (Eventually.of_forall fun _ => vecEuclideanNorm_nonneg _)] at hE
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hE
  have hbound (y : Vec d) : |newtonKernel (x - y) i * φ y| ≤
      B.indicator (fun y => A * S ^ (-(d : ℝ)) * E y) y := by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, abs_mul, mul_comm]
      refine mul_le_mul (hφ y) ?_ (abs_nonneg _)
        (mul_nonneg hA (Real.rpow_nonneg hS.le _))
      refine (abs_apply_le_vecEuclideanNorm _ _).trans_eq ?_
      have hneg : newtonKernel (y - x) = -newtonKernel (x - y) := by
        unfold newtonKernel
        rw [vecEuclideanNorm_sub_comm y x, ← neg_sub x y, smul_neg]
      change vecEuclideanNorm (newtonKernel (x - y)) = vecEuclideanNorm (newtonKernel (y - x))
      rw [hneg, vecEuclideanNorm_neg]
    · have h0 : φ y = 0 := by
        apply mollifierScaled_eq_zero hΦ hS
        by_contra! h
        refine hy ?_
        rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2 * S)]
        have htri := vecEuclideanNorm_add_le y (-x)
        rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at htri
        linarith only [htri, h, hxS]
      rw [h0, mul_zero, abs_zero, indicator_of_notMem hy]
  have hBm : MeasurableSet B := measurableSet_euclideanBall _ _
  have hI : Integrable (B.indicator (fun y => A * S ^ (-(d : ℝ)) * E y)) :=
    (integrable_indicator_iff hBm).mpr (hEi.const_mul _)
  have h1 : |∫ y, newtonKernel (x - y) i * φ y| ≤
      A * S ^ (-(d : ℝ)) * (Cn * (2 * S)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hI (Eventually.of_forall fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact hbound y
    rw [integral_indicator hBm, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hEb (mul_nonneg hA (Real.rpow_nonneg hS.le _))
  refine h1.trans ?_
  have hSpow : S ^ (-(d : ℝ)) * S = S ^ (1 - (d : ℝ)) := by
    rw [show 1 - (d : ℝ) = -(d : ℝ) + 1 by ring, Real.rpow_add_one hS.ne']
  have hd1 : 1 - (d : ℝ) ≤ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  calc A * S ^ (-(d : ℝ)) * (Cn * (2 * S))
      = A * (Cn * 2) * (S ^ (-(d : ℝ)) * S) := by ring
    _ ≤ A * (Cn * 2) * vecEuclideanNorm x ^ (1 - (d : ℝ)) := by
        rw [hSpow]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hxS hd1)
          (mul_nonneg hA (by positivity))

/-- Section 11. The Euclidean gradient bound, uniform in the scale. -/
theorem exists_dGammaS_norm_le (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ {x : Vec d}, x ≠ 0 →
      vecEuclideanNorm (Construction.dGammaS kit S x) ≤ C * vecEuclideanNorm x ^ (1 - (d : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_abs_dGammaS_le hd kit hΦ
  refine ⟨d * C, by positivity, fun {S} hS {x} hx => ?_⟩
  calc
    _ ≤ ∑ i, |Construction.dGammaS kit S x i| := vecEuclideanNorm_le_sum_abs _
    _ ≤ ∑ _ : Fin d, C * vecEuclideanNorm x ^ (1 - (d : ℝ)) :=
      Finset.sum_le_sum fun i _ => h hS i hx
    _ = _ := by simp only [Finset.sum_const, Fintype.card_fin, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Section 11. The Euclidean gradient bound with the
indicator of the open scale ball. -/
theorem exists_dGammaS_norm_le_indicator (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ {x : Vec d}, x ≠ 0 →
      vecEuclideanNorm (Construction.dGammaS kit S x) ≤
        (euclideanBall (0 : Vec d) S).indicator
          (fun y => C * vecEuclideanNorm y ^ (1 - (d : ℝ))) x := by
  obtain ⟨C, hC, h⟩ := exists_dGammaS_norm_le hd kit hΦ
  refine ⟨C, hC, fun {S} hS {x} hx => ?_⟩
  by_cases hxS : x ∈ euclideanBall (0 : Vec d) S
  · rw [indicator_of_mem hxS]
    exact h hS hx
  · rw [indicator_of_notMem hxS, dGammaS_eq_zero_off_open_ball hd kit hΦ hS hxS,
      vecEuclideanNorm_eq_zero_iff.mpr (show (0 : Vec d) = 0 from rfl)]

/-- Section 11. The whole-space kernel norms at conjugate exponent
`(2d)' = 2d/(2d-1)`, jointly bounded by a multiple of `S^{1/2}`. -/
theorem exists_gammaS_conj_norm_le (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S →
      let q : ℝ≥0∞ := Construction.conjExp (2 * d : ℝ)
      eLpNorm (fun x => vecEuclideanNorm (Construction.dGammaS kit S x)) q volume +
        ENNReal.ofReal S * eLpNorm (Construction.mollifierScaled kit.mollifier S) q volume ≤
          ENNReal.ofReal (C * S ^ (1 / 2 : ℝ)) := by
  let q : ℝ := (2 * d) / (2 * d - 1)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < (2 * d - 1 : ℝ) := by linarith
  have hq : 0 < q := div_pos (by linarith) hden
  have hqexp : 1 - (d : ℝ) + d / q = 1 / 2 := by
    dsimp [q]
    field_simp; ring
  have hsub : ((d : ℝ) - 1) * q < d := by
    dsimp [q]
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    linarith only [show (0 : ℝ) < d by linarith]
  obtain ⟨B, hB, hprofile⟩ := eLpNorm_le_of_newton_profile (d := d) (by omega) hq hsub
  obtain ⟨A, hA, hgrad⟩ := exists_dGammaS_norm_le hd kit hΦ
  let v := (volume (euclideanBall (0 : Vec d) 1)).toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hcs : HasCompactSupport kit.mollifier := by
    apply (isCompact_euclideanClosedBall (0 : Vec d) zero_le_one).of_isClosed_subset isClosed_closure
    intro y hy
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one).mpr
      (show vecEuclideanNorm (y - 0) < 1 from hΦ.2.2.2 hy).le
  obtain ⟨M, hM⟩ := hΦ.1.continuous.bounded_above_of_compact_support hcs
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let G := B * A * (2 : ℝ) ^ (1 / 2 : ℝ)
  let F := v ^ q⁻¹ * M
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨G + F, add_nonneg hG hF, fun {S} hS => ?_⟩
  change eLpNorm (fun x => vecEuclideanNorm (Construction.dGammaS kit S x))
    (ENNReal.ofReal q) volume + ENNReal.ofReal S *
      eLpNorm (Construction.mollifierScaled kit.mollifier S) (ENNReal.ofReal q) volume ≤ _
  let D := euclideanClosedBall (0 : Vec d) S
  let g : Vec d → ℝ := fun x => vecEuclideanNorm (Construction.dGammaS kit S x)
  have hmg : Measurable g := measurable_vecEuclideanNorm.comp
    (Measurable.of_eval fun i => measurable_fderiv_apply_const ℝ _ _)
  have hD : D ⊆ euclideanBall (0 : Vec d) (2 * S) := by
    intro x hx
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2 * S)).mpr
      (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mp hx).trans_lt (by linarith))
  have hg := hprofile 0 (show 0 < 2 * S by positivity) hA
    (isClosed_euclideanClosedBall _ _).measurableSet hD hmg
    (fun x _ hx => by
      simpa only [g, abs_of_nonneg (vecEuclideanNorm_nonneg _), sub_zero] using hgrad hS hx)
  rw [eLpNorm_restrict_eq_of_support_subset hmg.aestronglyMeasurable (s := D)
    (fun x hx => by
      by_contra h
      exact hx (by simp only [g, dGammaS_eq_zero_off_ball hd kit hΦ hS h, vecEuclideanNorm_eq_zero_iff.mpr rfl])),
    hqexp, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hS.le, ← mul_assoc] at hg
  let φ := Construction.mollifierScaled kit.mollifier S
  let U := euclideanBall (0 : Vec d) S
  have hmφ : Continuous φ := by
    unfold φ Construction.mollifierScaled
    exact continuous_const.mul (hΦ.1.continuous.comp (continuous_id.const_smul S⁻¹))
  have hb := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal q)
    (μ := volume.restrict U) hmφ.aestronglyMeasurable
    (Eventually.of_forall fun x => show ‖φ x‖ ≤ M * S ^ (-(d : ℝ)) by
      unfold φ Construction.mollifierScaled
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hS.le _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (Real.rpow_nonneg hS.le _))
  rw [eLpNorm_restrict_eq_of_support_subset hmφ.aestronglyMeasurable (fun x hx => by
    by_contra h
    have hn := fun hn => h ((mem_euclideanBall_iff_vecEuclideanNorm_lt hS).mpr
      (by simpa only [sub_zero] using hn))
    exact hx (mollifierScaled_eq_zero hΦ hS (not_lt.mp hn))),
    Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq.le,
    volume_euclideanBall_eq_unit_mul_of_pos 0 hS] at hb
  have hv' : volume (euclideanBall (0 : Vec d) 1) = ENNReal.ofReal v :=
    (ENNReal.ofReal_toReal (volume_euclideanBall_ne_top _ zero_le_one)).symm
  rw [hv', ← ENNReal.ofReal_mul (pow_nonneg hS.le d),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg hS.le d) hv) (inv_nonneg.mpr hq.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (pow_nonneg hS.le d) hv) _)] at hb
  have hrpow : S * ((S ^ d * v) ^ q⁻¹ * (M * S ^ (-(d : ℝ)))) = F * S ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (pow_nonneg hS.le d) hv, ← Real.rpow_natCast,
      ← Real.rpow_mul hS.le]
    calc
      _ = F * (S ^ (1 : ℝ) * S ^ ((d : ℝ) * q⁻¹) * S ^ (-(d : ℝ))) := by
        rw [Real.rpow_one]
        dsimp [F]
        ring
      _ = _ := by
        rw [← Real.rpow_add hS, ← Real.rpow_add hS]
        congr 2
        rw [div_eq_mul_inv] at hqexp
        linarith only [hqexp]
  calc
    _ ≤ ENNReal.ofReal (G * S ^ (1 / 2 : ℝ)) +
        ENNReal.ofReal S * ENNReal.ofReal ((S ^ d * v) ^ q⁻¹ * (M * S ^ (-(d : ℝ)))) :=
      add_le_add hg (mul_le_mul_right hb _)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hS.le, hrpow, ← ENNReal.ofReal_add (by positivity) (by positivity),
        add_mul]

end IsotropicDrift.Foundations.UpdateKernel

end
