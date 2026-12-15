/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GoodLambda.VitaliReduction
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import IsotropicDrift.Foundations.GoodLambda.Integration
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The normalized gradient maximal norm -/

public section

namespace IsotropicDrift.GoodLambda

open PDE MeasureTheory Set
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem avgLpNorm_of_nat_eq_moment (U : Set (Vec d)) (g : Vec d → ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict U)) {k : ℕ} (hk : 0 < k) :
    avgLpNorm (k : ℝ≥0∞) U g =
      ((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (|g x| ^ k)) ^ (1 / (k : ℝ)) := by
  have hk' : 0 < (k : ℝ≥0∞) := by exact_mod_cast hk
  rw [avgLpNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal hk'.ne'
    (ENNReal.natCast_ne_top k) (hg.smul_measure _), ENNReal.toReal_natCast,
    lintegral_smul_measure]
  simp_rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity : 0 ≤ (k : ℝ)),
    Real.rpow_natCast, smul_eq_mul]

private theorem avgLpNorm_sqrt_eq_moment (U : Set (Vec d)) (N : Vec d → ℝ≥0∞)
    (hN : Measurable N) {m : ℕ} (hm : 0 < m) (hi : (∫⁻ x in U, N x ^ m) ≠ ⊤) :
    avgLpNorm (2 * (m : ℝ≥0∞)) U (fun x => Real.sqrt (N x).toReal) =
      ((volume U)⁻¹ * ∫⁻ x in U, N x ^ m) ^ (1 / ((2 * m : ℕ) : ℝ)) := by
  have hNm : Measurable fun x => N x ^ m := hN.pow_const _
  have ht : ∀ᵐ x ∂volume.restrict U, N x ≠ ⊤ := by
    filter_upwards [ae_lt_top hNm hi] with x hx
    intro h
    rw [h, ENNReal.top_pow hm.ne'] at hx
    exact (lt_irrefl _) hx
  have hs : AEStronglyMeasurable (fun x => Real.sqrt (N x).toReal) (volume.restrict U) :=
    (Real.continuous_sqrt.measurable.comp hN.ennreal_toReal).aestronglyMeasurable
  rw [← show ((2 * m : ℕ) : ℝ≥0∞) = 2 * (m : ℝ≥0∞) by simp,
    avgLpNorm_of_nat_eq_moment U _ hs (Nat.mul_pos (by decide : 0 < 2) hm)]
  have he : (∫⁻ x in U, ENNReal.ofReal (|Real.sqrt (N x).toReal| ^ (2 * m))) =
      ∫⁻ x in U, N x ^ m := by
    apply lintegral_congr_ae
    filter_upwards [ht] with x hx
    rw [abs_of_nonneg (Real.sqrt_nonneg _), pow_mul, Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  rw [he]

private theorem normalize_gradient_moment (y : Vec d) {R : ℝ} (hR : 0 < R)
    (N : Vec d → ℝ≥0∞) (hN : Measurable N) (H : Vec d → ℝ) {m : ℕ} (hm : 0 < m)
    (lam₀ C : ℝ≥0∞) (hC : C ≠ ⊤) (hlam₀ : lam₀ ≠ ⊤)
    (hH : MemLp H (2 * (m : ℝ≥0∞)) (volume.restrict (eBall y (2 * R))))
    (hi : (∫⁻ x in eBall y ((3 / 2) * R), N x ^ m) ≤
      C * (volume (eBall y (2 * R)) * lam₀ ^ m +
        ∫⁻ x in eBall y (2 * R), ENNReal.ofReal (H x ^ (2 * m)))) :
    avgLpNorm (2 * (m : ℝ≥0∞)) (eBall y ((3 / 2) * R)) (fun x => Real.sqrt (N x).toReal) ≤
      max 1 (ENNReal.ofReal ((4 / 3 : ℝ) ^ d) * C) *
        (lam₀ ^ (1 / 2 : ℝ) + avgLpNorm (2 * (m : ℝ≥0∞)) (eBall y (2 * R)) H) := by
  let U := eBall y ((3 / 2) * R)
  let V := eBall y (2 * R)
  let L := ENNReal.ofReal ((4 / 3 : ℝ) ^ d)
  let J := ∫⁻ x in V, ENNReal.ofReal (H x ^ (2 * m))
  let p := 1 / ((2 * m : ℕ) : ℝ)
  have hV₀ : volume V ≠ 0 := (volume_eBall_pos y (by positivity : 0 < 2 * R)).ne'
  have hVt : volume V ≠ ⊤ := volume_eBall_ne_top y (by positivity : 0 < 2 * R)
  have hV : volume V = L * volume U := by
    have he : (4 / 3 : ℝ) * (3 / 2 * R) = 2 * R := by ring
    rw [show V = eBall y (2 * R) from rfl, ← he]
    exact volume_eBall_dilate y y (by positivity) (by norm_num)
  have habs (x : Vec d) : |H x| ^ (2 * m) = H x ^ (2 * m) := by
    simp only [pow_mul, sq_abs]
  have hJ : J ≠ ⊤ := by
    have hk : 0 < ((2 * m : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hm
    have hH' : MemLp H ((2 * m : ℕ) : ℝ≥0∞) (volume.restrict V) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hH
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hk.ne'
      (ENNReal.natCast_ne_top (2 * m)) hH'.eLpNorm_lt_top
    simp_rw [ENNReal.toReal_natCast, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity : 0 ≤ ((2 * m : ℕ) : ℝ)),
      Real.rpow_natCast, habs] at h
    exact h.ne
  have hfin : (∫⁻ x in U, N x ^ m) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ hi
    exact ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hVt (ENNReal.pow_ne_top hlam₀), hJ⟩)
  rw [avgLpNorm_sqrt_eq_moment U N hN hm hfin]
  have hHnorm : avgLpNorm (2 * (m : ℝ≥0∞)) V H = ((volume V)⁻¹ * J) ^ p := by
    rw [← show ((2 * m : ℕ) : ℝ≥0∞) = 2 * (m : ℝ≥0∞) by simp,
      avgLpNorm_of_nat_eq_moment V H hH.aestronglyMeasurable (Nat.mul_pos (by decide) hm)]
    simp_rw [habs]
    rfl
  rw [hHnorm]
  have hL₀ : L ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hInv : (volume U)⁻¹ = L * (volume V)⁻¹ := by
    rw [hV, ENNReal.mul_inv (Or.inl hL₀) (Or.inl ENNReal.ofReal_ne_top),
      ← mul_assoc, ENNReal.mul_inv_cancel hL₀ ENNReal.ofReal_ne_top, one_mul]
  have hp₀ : 0 ≤ p := by dsimp [p]; positivity
  have hp₁ : p ≤ 1 := by
    have h : 1 ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hm
    exact div_le_one_of_le₀ h (by positivity)
  have hscaled : (volume U)⁻¹ * (∫⁻ x in U, N x ^ m) ≤
      (L * C) * (lam₀ ^ m + (volume V)⁻¹ * J) := by
    have hi' : (∫⁻ x in U, N x ^ m) ≤ C * (volume V * lam₀ ^ m + J) := hi
    refine (mul_le_mul_right hi' _).trans_eq ?_
    rw [hInv]
    calc
      _ = (L * C) * ((volume V)⁻¹ * (volume V * lam₀ ^ m + J)) := by ac_rfl
      _ = _ := by rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hV₀ hVt, one_mul]
  have hroot : (lam₀ ^ m) ^ p = lam₀ ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    dsimp [p]
    push_cast
    field_simp
  have hK : (L * C) ^ p ≤ max 1 (L * C) := by
    calc
      _ ≤ (max 1 (L * C)) ^ p := ENNReal.rpow_le_rpow (le_max_right _ _) hp₀
      _ ≤ (max 1 (L * C)) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (le_max_left _ _) hp₁
      _ = _ := ENNReal.rpow_one _
  refine (ENNReal.rpow_le_rpow hscaled hp₀).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀]
  exact mul_le_mul' hK ((ENNReal.rpow_add_le_add_rpow _ _ hp₀ hp₁).trans_eq (by rw [hroot]))

/-- The volume-normalized form `e.grad.max`, Section 8,
deduced from the distribution hypothesis by the integration in the paper. -/
theorem gradient_maximal_norm (hd : 3 ≤ d) (A gamma : ℝ≥0)
    (hA : (3 : ℝ) ^ d < A) (hg : gamma ∈ Ioc 0 1) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C ≠ ⊤ ∧
    ∀ (m : ℕ), m ∈ ({d, 2 * d} : Set ℕ) →
    ∀ (f : Vec d → Vec d) (l : Vec d → ℝ≥0) (H : Vec d → ℝ)
      (_hf : Integrable (fun x => vecNormSq (f x)) volume)
      (_hl : ∀ x y, |(l x : ℝ) - l y| ≤ vecEuclideanNorm (x - y) / 8)
      (y : Vec d) (R : ℝ), 0 < R →
    let N := truncatedBallMaximal f l
    let B := fun s : ℝ => eBall y (s * R)
    let M := forcingMaximal (B 2) H
    let lam₀ := ballEnergy f y (2 * R)
    MemLp H (2 * (m : ℝ≥0∞)) (volume.restrict (B 2)) →
    (∀ s t : ℝ, 3 / 2 ≤ s → s < t → t ≤ 2 → ∀ lam : ℝ≥0,
      gradientLevel d s t lam₀ ≤ (lam : ℝ≥0∞) →
      volume (B s ∩ {x | (A : ℝ≥0∞) * lam < N x}) ≤
        (4 * (A : ℝ≥0∞) ^ (2 * d))⁻¹ * volume (B t ∩ {x | (lam : ℝ≥0∞) < N x}) +
          volume (B 2 ∩ {x | (gamma : ℝ≥0∞) * lam < M x})) →
    avgLpNorm (2 * (m : ℝ≥0∞)) (B (3 / 2)) (fun x => Real.sqrt (N x).toReal) ≤
      C * (lam₀ ^ (1 / 2 : ℝ) + avgLpNorm (2 * (m : ℝ≥0∞)) (B 2) H) := by
  obtain ⟨C, _, hCt, hbound⟩ := gradient_moment_bound hd A gamma hA hg
  let L := ENNReal.ofReal ((4 / 3 : ℝ) ^ d)
  refine ⟨max 1 (L * C), le_max_left _ _,
    (max_lt_iff.mpr ⟨by norm_num, lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt)⟩).ne, ?_⟩
  intro m hm f l H hf hl y R hR
  dsimp only
  intro hH hdist
  have hm₀ : 0 < m := by
    rcases (show m = d ∨ m = 2 * d from hm) with rfl | rfl <;> omega
  have htop : ballEnergy f y (2 * R) ≠ ⊤ := by
    unfold ballEnergy
    apply ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (volume_eBall_pos y (by positivity)).ne')
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ fun x => vecNormSq_nonneg (f x))]
    exact ENNReal.ofReal_ne_top
  exact normalize_gradient_moment y hR _ (measurable_truncatedBallMaximal f l hl)
    H hm₀ _ C hCt htop hH (hbound m hm f l H hf hl y R hR hH hdist)

end IsotropicDrift.GoodLambda
