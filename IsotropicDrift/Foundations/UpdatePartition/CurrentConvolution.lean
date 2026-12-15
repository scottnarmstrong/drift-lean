/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.UpdateKernel.Pointwise
import IsotropicDrift.Foundations.NewtonGreen.GreenPotential
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Hierarchy.Volume

/-!
# Hölder estimates for the update convolutions

The two kernels in Section 11 act on the scale ball with the
volume normalization used at Section 11.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

private theorem abs_integral_updateKernel_le {p q M S : ℝ}
    (hpq : Real.HolderConjugate p q) {k f : Vec d → ℝ}
    (hk : AEStronglyMeasurable k volume)
    (hsupp : ∀ y ∉ eBall 0 S, k y = 0)
    (hM : 0 ≤ M) (hkn : eLpNorm k (ENNReal.ofReal q) volume ≤ ENNReal.ofReal M)
    (x : Vec d) (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (eBall x S))) :
    |∫ y, k (x - y) * f y| ≤
      M * (eLpNorm f (ENNReal.ofReal p) (volume.restrict (eBall x S))).toReal := by
  let B := eBall x S
  have hB : MeasurableSet B :=
    (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have heq : (fun y => k (x - y) * f y) = B.indicator (fun y => k (x - y) * f y) := by
    funext y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
    rw [indicator_of_notMem hy, hsupp (x - y), zero_mul]
    change ¬ vecEuclideanNorm (y - x) < S at hy
    simpa only [eBall, mem_ofPred_eq, sub_zero, vecEuclideanNorm_sub_comm x y] using hy
  have htrans := volume.measurePreserving_sub_left x
  have hbound : eLpNorm (fun y => k (x - y)) (ENNReal.ofReal q) (volume.restrict B) ≤
      ENNReal.ofReal M := by
    refine (eLpNorm_restrict_le _ _ _ _).trans ?_
    change eLpNorm (k ∘ fun y => x - y) _ volume ≤ _
    rwa [eLpNorm_comp_measurePreserving hk htrans]
  rw [heq, integral_indicator hB]
  exact NewtonGreen.abs_integral_mul_le_of_eLpNorm hpq hf hbound hM

private theorem eLpNorm_updateBall_toReal (hd : 0 < d) {S : ℝ} (hS : 0 < S)
    (x : Vec d) (f : Vec d → ℝ) :
    (eLpNorm f (2 * d : ℕ) (volume.restrict (eBall x S))).toReal =
      ((volume (eBall (0 : Vec d) 1)).toReal ^ (2 * (d : ℝ))⁻¹) *
        S ^ (1 / 2 : ℝ) * (avgLpNorm (2 * d : ℕ) (eBall x S) f).toReal := by
  have hV := volume_eBall_scale (0 : Vec d) x one_pos hS
  rw [div_one] at hV
  have hV0 := volume_eBall_pos x hS
  have hVt := volume_eBall_ne_top x S
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he : (1 / (↑(2 * d) : ℝ≥0∞)).toReal = (2 * (d : ℝ))⁻¹ := by
    rw [Nat.cast_mul, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    norm_num
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hVt, he]
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv]
  have hVr : 0 < (volume (eBall x S)).toReal := ENNReal.toReal_pos hV0 hVt
  have hscale : (volume (eBall x S)).toReal ^ (2 * (d : ℝ))⁻¹ =
      (volume (eBall (0 : Vec d) 1)).toReal ^ (2 * (d : ℝ))⁻¹ * S ^ (1 / 2 : ℝ) := by
    rw [hV, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hS.le _),
      Real.mul_rpow (pow_nonneg hS.le _) ENNReal.toReal_nonneg, ← Real.rpow_natCast,
      ← Real.rpow_mul hS.le, mul_comm]
    congr 2
    field_simp [hd'.ne']
  rw [← hscale, ← mul_assoc, ← Real.mul_rpow hVr.le (inv_nonneg.mpr hVr.le),
    mul_inv_cancel₀ hVr.ne', Real.one_rpow, one_mul]

/-- The two convolution estimates used at Section 11. The mollifier
is fixed as in the paper, and the constant is chosen before the scale and
the convolved data. -/
theorem exists_update_convolution_bounds (hd : 3 ≤ d) (kit : Kit d)
    (hΦ : MollifierSpec kit.mollifier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ (x : Vec d) (f : Vec d → ℝ),
      MemLp f (2 * d : ℕ) (volume.restrict (eBall x S)) →
      (∀ i : Fin d, |∫ y, dGammaS kit S (x - y) i * f y| ≤
        C * S * (avgLpNorm (2 * d : ℕ) (eBall x S) f).toReal) ∧
      |∫ y, mollifierScaled kit.mollifier S (x - y) * f y| ≤
        C * (avgLpNorm (2 * d : ℕ) (eBall x S) f).toReal := by
  let p : ℝ := 2 * d
  let q : ℝ := p / (p - 1)
  have hp : 1 < p := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [p]
    linarith only [hd']
  have hpq : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp
  have hpcast : ENNReal.ofReal p = (↑(2 * d) : ℝ≥0∞) := by
    rw [show p = ((2 * d : ℕ) : ℝ) by simp only [p, Nat.cast_mul, Nat.cast_ofNat], ENNReal.ofReal_natCast]
  obtain ⟨A, hA, hb⟩ := UpdateKernel.exists_gammaS_conj_norm_le hd kit hΦ
  let V := (volume (eBall (0 : Vec d) 1)).toReal ^ (2 * (d : ℝ))⁻¹
  have hV : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨A * V, mul_nonneg hA hV, fun {S} hS x f hf => ?_⟩
  have hpow := Real.rpow_nonneg hS.le (1 / 2 : ℝ)
  have hSr : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) = S := by
    rw [← Real.rpow_add hS, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  specialize hb hS
  change eLpNorm (fun y => vecEuclideanNorm (dGammaS kit S y)) (ENNReal.ofReal q) volume +
      ENNReal.ofReal S * eLpNorm (mollifierScaled kit.mollifier S) (ENNReal.ofReal q) volume ≤ _ at hb
  have hφ : Continuous (mollifierScaled kit.mollifier S) := by
    unfold mollifierScaled
    exact continuous_const.mul (hΦ.1.continuous.comp (continuous_id.const_smul S⁻¹))
  have hnorm := eLpNorm_updateBall_toReal (show 0 < d by omega) hS x f
  change _ = V * S ^ (1 / 2 : ℝ) * _ at hnorm
  rw [← hpcast] at hf
  constructor
  · intro i
    have hmeas : AEStronglyMeasurable (fun y => dGammaS kit S y i) volume :=
      (measurable_fderiv_apply_const ℝ (gammaS kit S) (basisVec i)).aestronglyMeasurable
    have hk : eLpNorm (fun y => dGammaS kit S y i) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (A * S ^ (1 / 2 : ℝ)) :=
      (eLpNorm_mono_real hmeas fun y => by
        rw [Real.norm_eq_abs]
        exact abs_apply_le_vecEuclideanNorm _ _).trans (le_self_add.trans hb)
    have h := abs_integral_updateKernel_le hpq hmeas
      (fun y hy => congrFun (UpdateKernel.dGammaS_eq_zero_off_open_ball hd kit hΦ hS
        (fun hyB => hy ((mem_euclideanBall_iff_vecEuclideanNorm_lt hS).mp hyB))) i)
      (mul_nonneg hA hpow) hk x hf
    rw [hpcast, hnorm] at h
    convert h using 1
    calc
      _ = A * V * (S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ)) * _ := by rw [hSr]
      _ = _ := by ring
  · have hk : eLpNorm (mollifierScaled kit.mollifier S) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (A * S ^ (1 / 2 : ℝ) / S) := by
      apply (ENNReal.mul_le_mul_iff_right ((ENNReal.ofReal_pos.mpr hS).ne')
        ENNReal.ofReal_ne_top).mp
      rw [← ENNReal.ofReal_mul hS.le, mul_div_cancel₀ _ hS.ne']
      exact le_add_self.trans hb
    have h := abs_integral_updateKernel_le hpq hφ.aestronglyMeasurable
      (fun y hy => UpdateKernel.mollifierScaled_eq_zero hΦ hS
        (not_lt.mp (fun hlt => hy (by simpa only [eBall, mem_ofPred_eq, sub_zero] using hlt))))
      (div_nonneg (mul_nonneg hA hpow) hS.le) hk x hf
    rw [hpcast, hnorm] at h
    convert h using 1
    rw [div_mul_eq_mul_div, ← mul_assoc]
    have he : A * S ^ (1 / 2 : ℝ) * (V * S ^ (1 / 2 : ℝ)) = A * V * S := by
      calc
        _ = A * V * (S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [hSr]
    rw [he]
    field_simp

end IsotropicDrift.Construction

end
