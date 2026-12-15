/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.CrescentSobolev
public import IsotropicDrift.Foundations.Poincare.CrescentNeumann
public import IsotropicDrift.Foundations.Poincare.ScalarFlux
import PDEFoundation.Measure.BallVolume

/-!
# Higher-integrability supported flux on a crescent

For the exterior Poincaré proof in Section 4 of an earlier version, (E.4), dualizing the
crescent Sobolev inequality gives a supported zero-normal current.
The volume factor is recorded as an ordinary Lebesgue scaling power.
-/

public section

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

private theorem scaledPhysicalCrescent_subset_ball {q : ℝ}
    (T : CoordEquiv d) (β z : Vec d) (I : Finset (Fin d)) {R : ℝ} (hR : 0 < R) :
    scaledPhysicalCrescent z R T β I q ⊆ euclideanBall z (R * q) := by
  have hsub : scaledPhysicalCrescent z R T β I q ⊆
      translateSet z (R • roundAnnulus 0 1 q) := by
    intro x hx
    rw [scaledPhysicalCrescent, mem_translateSet_iff_sub_mem] at hx
    rw [mem_translateSet_iff_sub_mem]
    obtain ⟨y, hy, hyx⟩ := hx
    exact ⟨y, hy.1, hyx⟩
  rw [smul_roundAnnulus hR, translateSet_roundAnnulus, smul_zero, zero_add, mul_one] at hsub
  exact hsub.trans sdiff_subset

private theorem volume_scaledPhysicalCrescent_le {Q : ℝ} (hQ : 0 < Q)
    (T : CoordEquiv d) (β z : Vec d) (I : Finset (Fin d)) {R : ℝ} (hR : 0 < R) :
    volume (scaledPhysicalCrescent z R T β I Q) ≤
      ENNReal.ofReal (R ^ d) * volume (euclideanBall (0 : Vec d) Q) := by
  refine (measure_mono (scaledPhysicalCrescent_subset_ball T β z I hR)).trans_eq ?_
  rw [volume_euclideanBall_eq_unit_mul_of_pos z (mul_pos hR hQ),
    volume_euclideanBall_eq_unit_mul_of_pos (0 : Vec d) hQ, mul_pow,
    ENNReal.ofReal_mul (pow_nonneg hR.le _)]
  ac_rfl

/-- A centered scalar datum yields a zero-normal higher-integrability flux on
the physical crescent. The constant is uniform in the chart parameters and
the physical scale, with the scaling power displayed in ordinary norms. -/
theorem exists_uniform_flux_on_scaledPhysicalCrescent (hd : 2 ≤ d)
    {Q p h a : ℝ} (hQ : 1 < Q) (K : ℝ) (hp : 1 < p)
    (hpd : Real.conjExponent p < d) (hha : h.HolderConjugate a)
    (ha : a ≤ sobolevConjugate d (Real.conjExponent p)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (T : CoordEquiv d) (β : Vec d),
      ‖T.toContinuousLinearMap‖ ≤ K → ‖T.symm.toContinuousLinearMap‖ ≤ K →
      ‖β‖ ≤ K → vecNormSq (T.symm β) ≤ (1 / (4 * Q)) ^ 2 →
      ∀ (I : Finset (Fin d)) (z : Vec d) (R : ℝ), 0 < R →
      ∀ {g : Vec d → ℝ}, let W := scaledPhysicalCrescent z R T β I Q
        MemLpOn W (ENNReal.ofReal h) g → MeanZeroOn W g →
        ∃ w : Vec d → Vec d, GradMemLpOn W (ENNReal.ofReal p) w ∧
          euclideanFieldELpNormOn W (ENNReal.ofReal p) w ≤
            C * ENNReal.ofReal (R ^ (1 + (d : ℝ) * (1 / p - 1 / h))) *
              eLpNormOn W (ENNReal.ofReal h) g ∧
          ∀ u : W1pFunction W (ENNReal.ofReal (Real.conjExponent p)),
            (∫ x in W, vecDot (w x) (u.grad x)) = ∫ x in W, g x * u x := by
  let s := Real.conjExponent p
  let sStar := sobolevConjugate d s
  let δ := 1 / a - 1 / sStar
  have hps := Real.HolderConjugate.conjExponent hp
  have hs : 1 < s := hps.symm.lt
  have hd0 : (0 : ℝ) < d := (zero_lt_one.trans hs).trans hpd
  have hQp := zero_lt_one.trans hQ
  have haP := hha.symm.pos
  have hδ : 0 ≤ δ := sub_nonneg.mpr (one_div_le_one_div_of_le haP ha)
  let V := volume (euclideanBall (0 : Vec d) Q)
  have hVfin : V ≠ ∞ := volume_euclideanBall_ne_top _ hQp.le
  obtain ⟨C, hC, hP⟩ := exists_uniform_sobolev_poincare_on_scaledPhysicalCrescent hd hQ K hs hpd
  refine ⟨C * V ^ δ, ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg hδ hVfin),
    fun T β hT hTi hβ hsmall I z R hR g hg hg₀ => ?_⟩
  let W := scaledPhysicalCrescent z R T β I Q
  have hFin : volume W < ∞ :=
    (isOpen_bounded_scaledPhysicalCrescent hQ T β z I hR).2.measure_lt_top
  have hWvol : volume W ≤ ENNReal.ofReal (R ^ d) * V :=
    volume_scaledPhysicalCrescent_le hQp T β z I hR
  have hδscale : (d : ℝ) * δ = 1 + (d : ℝ) * (1 / p - 1 / h) := by
    have hh := hha.inv_add_inv_eq_one
    have hp' := hps.inv_add_inv_eq_one
    have hstar : 1 / sStar = 1 / s - 1 / (d : ℝ) := by
      unfold sStar sobolevConjugate
      field_simp [ne_of_gt hd0, (zero_lt_one.trans hs).ne', (sub_pos.mpr hpd).ne']
    change (d : ℝ) * (1 / a - 1 / sStar) = _
    rw [hstar]
    have ha' : a⁻¹ = 1 - h⁻¹ := by linarith only [hh]
    have hs' : s⁻¹ = 1 - p⁻¹ := by
      change p⁻¹ + s⁻¹ = 1 at hp'
      linarith only [hp']
    simp only [one_div]
    rw [ha', hs']
    field_simp [ne_of_gt hd0]
    ring
  have hscale (u : W1pFunction W (ENNReal.ofReal s)) :
      ∃ c : ℝ, eLpNormOn W (ENNReal.ofReal a) (fun x => u x - c) ≤
        (C * volume W ^ δ) * euclideanFieldELpNormOn W (ENNReal.ofReal s) u.grad := by
    obtain ⟨c, hc⟩ := hP T β hT hTi hβ hsmall I z R hR u
    refine ⟨c, ?_⟩
    have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal ha)
      (u.memLp.aestronglyMeasurable.sub (aestronglyMeasurable_const (b := c)))
    rw [ENNReal.toReal_ofReal haP.le, ENNReal.toReal_ofReal
      (sobolevConjugate_pos (zero_lt_one.trans hs) hpd).le, Measure.restrict_apply_univ] at he
    exact he.trans ((mul_le_mul_left hc (volume W ^ δ)).trans_eq (by ac_rfl))
  obtain ⟨w, hw, hb, hwpair⟩ := exists_flux_of_centered_sobolev hFin hp hha
    (ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg hδ hFin.ne)) hscale hg hg₀
  refine ⟨w, hw, hb.trans ?_, hwpair⟩
  have hVol := ENNReal.rpow_le_rpow hWvol hδ
  rw [ENNReal.mul_rpow_of_nonneg _ _ hδ, ENNReal.ofReal_pow hR.le, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hR.le (by positivity : 0 ≤ (d : ℝ) * δ),
    hδscale] at hVol
  exact (mul_le_mul_left (mul_le_mul_right hVol C) (eLpNormOn W (ENNReal.ofReal h) g)).trans_eq
    (by ac_rfl)

/-- The two ordinary norms in Section 4 of an earlier version (E.4), for a mean-zero
scalar datum on a crescent. This allows the full critical gain at (h=5/2)
and the smaller gain at (h=3) used in dimension three. -/
theorem exists_uniform_flux_two_norms_on_scaledPhysicalCrescent (hd : 3 ≤ d)
    {Q p h : ℝ} (hQ : 1 < Q) (K : ℝ) (hh : 2 ≤ h) (hhp : h ≤ p)
    (hgap : 1 / h - 1 / p ≤ 1 / (d : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (T : CoordEquiv d) (β : Vec d),
      ‖T.toContinuousLinearMap‖ ≤ K → ‖T.symm.toContinuousLinearMap‖ ≤ K →
      ‖β‖ ≤ K → vecNormSq (T.symm β) ≤ (1 / (4 * Q)) ^ 2 →
      ∀ (I : Finset (Fin d)) (z : Vec d) (R : ℝ), 0 < R →
      ∀ {g : Vec d → ℝ}, let W := scaledPhysicalCrescent z R T β I Q
        MemLpOn W (ENNReal.ofReal h) g → MeanZeroOn W g →
        ∃ w : Vec d → Vec d, GradMemLpOn W (ENNReal.ofReal p) w ∧
          euclideanFieldELpNormOn W (ENNReal.ofReal h) w +
              ENNReal.ofReal (R ^ ((d : ℝ) * (1 / h - 1 / p))) *
                euclideanFieldELpNormOn W (ENNReal.ofReal p) w ≤
            C * ENNReal.ofReal R * eLpNormOn W (ENNReal.ofReal h) g ∧
          ∀ u : W1pFunction W (ENNReal.ofReal (Real.conjExponent p)),
            (∫ x in W, vecDot (w x) (u.grad x)) = ∫ x in W, g x * u x := by
  let s := Real.conjExponent p
  let a := Real.conjExponent h
  let ν := 1 / h - 1 / p
  let V := volume (euclideanBall (0 : Vec d) Q)
  have hh₁ : 1 < h := (by norm_num : (1 : ℝ) < 2).trans_le hh
  have hp := hh₁.trans_le hhp
  have hhs := Real.HolderConjugate.conjExponent hh₁
  have hps := Real.HolderConjugate.conjExponent hp
  have hs : 0 < s := hps.symm.pos
  have ha : 0 < a := hhs.symm.pos
  have hd0 : 0 < (d : ℝ) := by positivity
  have hsd : s < d := by
    have h₂ : s ≤ 2 := (div_le_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
    exact h₂.trans_lt (by exact_mod_cast (show 2 < d by omega))
  have hstar : 1 / sobolevConjugate d s = 1 / s - 1 / (d : ℝ) := by
    unfold sobolevConjugate
    field_simp [hd0.ne', hs.ne', (sub_pos.mpr hsd).ne']
  have hsa : a ≤ sobolevConjugate d s := by
    apply (one_div_le_one_div (sobolevConjugate_pos hs hsd) ha).mp
    rw [hstar]
    have hh' : h⁻¹ + a⁻¹ = 1 := hhs.inv_add_inv_eq_one
    have hp' : p⁻¹ + s⁻¹ = 1 := hps.inv_add_inv_eq_one
    simp only [one_div] at hgap ⊢
    linarith only [hgap, hh', hp']
  have hQp := zero_lt_one.trans hQ
  have hν : 0 ≤ ν := sub_nonneg.mpr (one_div_le_one_div_of_le hhs.pos hhp)
  have hVfin : V ≠ ∞ := volume_euclideanBall_ne_top _ hQp.le
  obtain ⟨C, hC, hFlux⟩ := exists_uniform_flux_on_scaledPhysicalCrescent (show 2 ≤ d by omega) hQ K hp hsd hhs hsa
  refine ⟨(V ^ ν + 1) * C,
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg hν hVfin,
      ENNReal.one_ne_top⟩) hC, fun T β hT hTi hβ hsmall I z R hR g hg hg₀ => ?_⟩
  let W := scaledPhysicalCrescent z R T β I Q
  obtain ⟨w, hw, hb, hwPair⟩ := hFlux T β hT hTi hβ hsmall I z R hR hg hg₀
  refine ⟨w, hw, ?_, hwPair⟩
  have hWvol : volume W ≤ ENNReal.ofReal (R ^ d) * V :=
    volume_scaledPhysicalCrescent_le hQp T β z I hR
  have hv := ENNReal.rpow_le_rpow hWvol hν
  rw [ENNReal.mul_rpow_of_nonneg _ _ hν, ENNReal.ofReal_pow hR.le, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hR.le (mul_nonneg hd0.le hν)] at hv
  have hnorm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hhp)
    hw.memLp_vecEuclideanNorm.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hhs.nonneg, ENNReal.toReal_ofReal (zero_lt_one.trans hp).le, Measure.restrict_apply_univ] at hnorm
  have hlow : euclideanFieldELpNormOn W (ENNReal.ofReal h) w ≤
      euclideanFieldELpNormOn W (ENNReal.ofReal p) w * (ENNReal.ofReal (R ^ ((d : ℝ) * ν)) * V ^ ν) :=
    hnorm.trans (mul_le_mul_right hv _)
  have he : ENNReal.ofReal (R ^ ((d : ℝ) * ν)) *
      ENNReal.ofReal (R ^ (1 + (d : ℝ) * (1 / p - 1 / h))) = ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR,
      show (d : ℝ) * ν + (1 + (d : ℝ) * (1 / p - 1 / h)) = 1 by dsimp [ν]; ring,
      Real.rpow_one]
  calc
    _ ≤ (V ^ ν + 1) * (ENNReal.ofReal (R ^ ((d : ℝ) * ν)) *
        (C * ENNReal.ofReal (R ^ (1 + (d : ℝ) * (1 / p - 1 / h))) *
          eLpNormOn W (ENNReal.ofReal h) g)) := by
      rw [add_mul, one_mul]
      exact add_le_add
        ((hlow.trans (mul_le_mul_left hb _)).trans_eq (by ac_rfl))
        (mul_le_mul_right hb _)
    _ = _ := by
      rw [← he]
      ac_rfl

end IsotropicDrift.Foundations.Poincare
