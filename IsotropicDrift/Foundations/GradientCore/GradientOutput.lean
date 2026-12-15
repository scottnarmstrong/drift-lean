/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.EnergyScale
import IsotropicDrift.Foundations.GoodLambda.Differentiation
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Gradient moments and normalized output norms -/

public section

open PDE MeasureTheory Set
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

/-- The gradient moment on the zero-cutoff part of a ball is controlled
by its maximal moment (Section 8). -/
theorem sampled_gradient_moment_le (hd : 3 ≤ d) (f : Vec d → Vec d)
    (l : Vec d → ℝ≥0) (T : Set (Vec d)) (y : Vec d) (R : ℝ) (m : ℕ)
    (hR : 0 < R) (hT : MeasurableSet T) (hf : Integrable (fun w => vecNormSq (f w)) volume)
    (hcut : ∀ x ∈ T ∩ eBall y R, l x = 0) :
    (∫⁻ x in T ∩ eBall y R, (ENNReal.ofReal (vecNormSq (f x))) ^ m) ≤
      ∫⁻ x in eBall y ((3 / 2) * R), (truncatedBallMaximal f l x) ^ m := by
  have hloc : ∀ᵐ x ∂volume.restrict (T ∩ eBall y R),
      (ENNReal.ofReal (vecNormSq (f x))) ^ m ≤ (truncatedBallMaximal f l x) ^ m := by
    have ha := ae_energy_le_truncatedBallMaximal_of_cutoff_zero hd f l hf
    have hm := hT.inter (isOpen_eBall y R).measurableSet
    filter_upwards [ae_restrict_mem (μ := volume) hm, ha.filter_mono (ae_mono Measure.restrict_le_self)]
      with x hx hax
    exact pow_le_pow_left' (hax (hcut x hx)) _
  exact (lintegral_mono_ae hloc).trans (lintegral_mono_set fun x hx =>
    (show vecEuclideanNorm (x - y) < R from hx.2).trans_le (by linarith only [hR]))

private theorem avgLpNorm_even {U : Set (Vec d)} {m : ℕ} (hm : 0 < m)
    {F : Vec d → ℝ} (hF : AEStronglyMeasurable F (volume.restrict U)) :
    avgLpNorm (2 * (m : ℝ≥0∞)) U F =
      ((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (F x ^ (2 * m))) ^ (1 / ((2 * m : ℕ) : ℝ)) := by
  have hp : 0 < ((2 * m : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hm
  rw [← show ((2 * m : ℕ) : ℝ≥0∞) = 2 * (m : ℝ≥0∞) by norm_num, avgLpNorm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp.ne' (ENNReal.natCast_ne_top _) (hF.smul_measure _),
    ENNReal.toReal_natCast, lintegral_smul_measure]
  have he (x : Vec d) : |F x| ^ (2 * m) = F x ^ (2 * m) := by simp only [pow_mul, sq_abs]
  simp_rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
    (by positivity : 0 ≤ ((2 * m : ℕ) : ℝ)), Real.rpow_natCast, he, smul_eq_mul]

private theorem lintegral_vector_even {U : Set (Vec d)} {f : Vec d → Vec d} (m : ℕ) :
    (∫⁻ x in U, ENNReal.ofReal (vecEuclideanNorm (f x) ^ (2 * m))) =
      ∫⁻ x in U, ENNReal.ofReal (vecNormSq (f x)) ^ m := by
  simp_rw [pow_mul, vecEuclideanNorm_sq, ENNReal.ofReal_pow (vecNormSq_nonneg _)]

/-- Conversion of the bound on the 2m-th moment to the normalized norm
at the end of Section 8. A factor 2^d converts
the measure of 2B to that of B. -/
theorem normalized_gradient_norm_of_moment {m : ℕ} (hm : 0 < m) (y : Vec d)
    {R : ℝ} (hR : 0 < R) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (f p : Vec d → Vec d) (H : Vec d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (eBall y R)))
    (hp : MemVectorL2On (eBall y (2 * R)) p)
    (hH : MemLp H (2 * (m : ℝ≥0∞)) (volume.restrict (eBall y (2 * R))))
    (hM : (∫⁻ x in eBall y R, ENNReal.ofReal (vecNormSq (f x)) ^ m) ≤
      C * (volume (eBall y (2 * R)) * ballEnergy p y (2 * R) ^ m +
        ∫⁻ x in eBall y (2 * R), ENNReal.ofReal (H x ^ (2 * m)))) :
    VecMemLp (2 * (m : ℝ≥0∞)) (eBall y R) f ∧
    vecAvgLpNorm (2 * (m : ℝ≥0∞)) (eBall y R) f ≤
      max 1 (ENNReal.ofReal ((2 : ℝ) ^ d) * C) *
        (vecAvgLpNorm 2 (eBall y (2 * R)) p +
          avgLpNorm (2 * (m : ℝ≥0∞)) (eBall y (2 * R)) H) := by
  let U := eBall y (2 * R)
  let B := eBall y R
  let L := ENNReal.ofReal ((2 : ℝ) ^ d)
  let J := ∫⁻ x in U, ENNReal.ofReal (H x ^ (2 * m))
  let k := ballEnergy p y (2 * R)
  let q := 1 / ((2 * m : ℕ) : ℝ)
  have hU₀ := (volume_eBall_pos y (by positivity : 0 < 2 * R)).ne'
  have hUt := volume_eBall_ne_top y (by positivity : 0 < 2 * R)
  have hV : volume U = L * volume B := volume_eBall_dilate y y hR (by norm_num)
  have hk : k ≠ ⊤ := by
    have hpi : IntegrableOn (fun x => vecNormSq (p x)) U := by
      simpa only [vecEuclideanNorm_sq, volumeOn, IntegrableOn] using hp.memLp_vecEuclideanNorm.integrable_sq
    rw [show k = ballEnergy p y (2 * R) from rfl, ballEnergy_eq_ofReal_average (by positivity) hpi]
    exact ENNReal.ofReal_ne_top
  have hc : ((2 * m : ℕ) : ℝ≥0∞) = 2 * (m : ℝ≥0∞) := by norm_num
  have hExp : 0 < ((2 * m : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hm
  have hJ : J ≠ ⊤ := by
    have hi := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hExp.ne' (ENNReal.natCast_ne_top _)
      (show eLpNorm H (((2 * m : ℕ) : ℝ≥0∞)) (volume.restrict U) < ⊤ from hc ▸ hH.eLpNorm_lt_top)
    have he (x : Vec d) : |H x| ^ (2 * m) = H x ^ (2 * m) := by simp only [pow_mul, sq_abs]
    simp_rw [ENNReal.toReal_natCast, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity : 0 ≤ ((2 * m : ℕ) : ℝ)),
      Real.rpow_natCast, he] at hi
    exact hi.ne
  have hfN := continuous_vecEuclideanNorm.comp_aestronglyMeasurable hf
  have hfinite : (∫⁻ x in B, ENNReal.ofReal (vecNormSq (f x)) ^ m) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hUt (ENNReal.pow_ne_top hk), hJ⟩)) hM
  have hfNmem : MemLp (fun x => vecEuclideanNorm (f x)) (2 * (m : ℝ≥0∞)) (volume.restrict B) := by
    rw [memLp_iff, ← hc, eLpNorm_eq_lintegral_rpow_enorm_toReal hExp.ne'
      (ENNReal.natCast_ne_top _) hfN, ENNReal.toReal_natCast]
    simp_rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (vecEuclideanNorm_nonneg _) (by positivity : 0 ≤ ((2 * m : ℕ) : ℝ)),
      Real.rpow_natCast, lintegral_vector_even]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfinite
  refine ⟨fun i => hfNmem.mono ((continuous_apply i).comp_aestronglyMeasurable hf)
    (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact abs_apply_le_vecEuclideanNorm (f x) i)), ?_⟩
  rw [vecAvgLpNorm, avgLpNorm_even hm hfN, lintegral_vector_even, avgLpNorm_even hm hH.aestronglyMeasurable]
  have hpN := hp.memLp_vecEuclideanNorm.aestronglyMeasurable
  rw [show vecAvgLpNorm 2 U p = k ^ (1 / 2 : ℝ) by
    dsimp only [vecAvgLpNorm, k]
    rw [show (2 : ℝ≥0∞) = 2 * ((1 : ℕ) : ℝ≥0∞) by norm_num,
      avgLpNorm_even (by decide : 0 < (1 : ℕ)) hpN, lintegral_vector_even]
    simp only [pow_one, Nat.mul_one, Nat.cast_ofNat, ballEnergy]]
  have hL₀ : L ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hInv : (volume B)⁻¹ = L * (volume U)⁻¹ := by
    rw [hV, ENNReal.mul_inv (Or.inl hL₀)
      (Or.inr (volume_eBall_pos _ hR).ne'), ← mul_assoc,
      ENNReal.mul_inv_cancel hL₀ ENNReal.ofReal_ne_top, one_mul]
  have hscaled : (volume B)⁻¹ * (∫⁻ x in B, ENNReal.ofReal (vecNormSq (f x)) ^ m) ≤
      (L * C) * (k ^ m + (volume U)⁻¹ * J) := by
    change (∫⁻ x in B, ENNReal.ofReal (vecNormSq (f x)) ^ m) ≤
      C * (volume U * k ^ m + J) at hM
    refine (mul_le_mul_right hM _).trans_eq ?_
    rw [hInv]
    calc
      _ = (L * C) * ((volume U)⁻¹ * (volume U * k ^ m + J)) := by ac_rfl
      _ = _ := by rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hU₀ hUt, one_mul]
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := by
    have hv : 1 ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hm
    exact div_le_one_of_le₀ hv (by positivity)
  have hpw : (k ^ m) ^ q = k ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    dsimp only [q]
    push_cast
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hm']
  have hC' : (L * C) ^ q ≤ max 1 (L * C) := by
    refine (ENNReal.rpow_le_rpow (le_max_right (1 : ℝ≥0∞) _) hq₀).trans ?_
    simpa only [ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow_of_exponent_le (le_max_left (1 : ℝ≥0∞) (L * C)) hq₁
  refine (ENNReal.rpow_le_rpow hscaled hq₀).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀]
  exact mul_le_mul' hC' ((ENNReal.rpow_add_le_add_rpow _ _ hq₀ hq₁).trans_eq (by rw [hpw]))

end IsotropicDrift.Foundations.GradientCore

end
