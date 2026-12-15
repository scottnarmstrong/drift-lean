/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GoodLambda.VitaliReduction
import IsotropicDrift.Foundations.GoodLambda.TailMoments
import IsotropicDrift.Foundations.GoodLambda.HoleFilling
import PDEFoundation.Measure.BallMaximalStrongMoment
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Integration of the gradient distribution inequality -/

public section

namespace IsotropicDrift.GoodLambda

open PDE MeasureTheory Set
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem gradient_contraction {A : ℝ≥0} (hA : 1 ≤ A) {m : ℕ} (hm : m ≤ 2 * d) :
    (A : ℝ≥0∞) ^ m * (4 * (A : ℝ≥0∞) ^ (2 * d))⁻¹ ≤ 1 / 4 := by
  have hA' : (1 : ℝ≥0∞) ≤ (A : ℝ≥0∞) := by exact_mod_cast hA
  have h := pow_le_pow_right₀ hA' hm
  refine (mul_le_mul_left h _).trans_eq ?_
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    mul_comm ((A : ℝ≥0∞) ^ (2 * d)) (4⁻¹ : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (pow_ne_zero _ (zero_lt_one.trans_le hA').ne')
      (ENNReal.pow_ne_top ENNReal.coe_ne_top), mul_one, ENNReal.div_eq_inv_mul, mul_one]

private theorem forcing_moment_le {m : ℕ} (hm : 1 < m)
    (U : Set (Vec d)) (hU : MeasurableSet U) (H : Vec d → ℝ)
    (hH : MemLp H (2 * (m : ℝ≥0∞)) (volume.restrict U)) :
    (∫⁻ x in U, (forcingMaximal U H x) ^ m) ≤
      ENNReal.ofReal ((2 : ℝ) ^ m * (3 : ℝ) ^ d * m / (m - 1)) *
        ∫⁻ x in U, ENNReal.ofReal (H x ^ (2 * m)) := by
  let b := U.indicator (fun x => H x ^ 2)
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hpow := hH.norm_rpow_div (2 : ℝ≥0∞)
  rw [mul_comm, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel h2 h2top, mul_one] at hpow
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hpow
  have hb : MemLp b (ENNReal.ofReal (m : ℝ)) volume := by
    rw [ENNReal.ofReal_natCast]
    exact (memLp_indicator_iff_restrict hU).2 hpow
  have hmR : 1 < (m : ℝ) := by exact_mod_cast hm
  have h := lintegral_rpow_uncenteredBallMaximal_le b hmR hb
  have heq : (fun x => ENNReal.ofReal (|b x| ^ (m : ℝ))) =
      U.indicator (fun x => ENNReal.ofReal (H x ^ (2 * m))) := by
    funext x
    by_cases hx : x ∈ U
    · simp only [b, indicator_of_mem hx, abs_of_nonneg (sq_nonneg (H x)), Real.rpow_natCast, pow_mul]
    · simp only [b, indicator_of_notMem hx, abs_zero, Real.zero_rpow (ne_of_gt (zero_lt_one.trans hmR)),
        ENNReal.ofReal_zero]
  rw [heq, lintegral_indicator hU] at h
  exact (setLIntegral_le_lintegral _ _).trans (by simpa only [forcingMaximal, b, ENNReal.rpow_natCast,
    Real.rpow_natCast] using h)

private theorem gradient_threshold_power {m : ℕ} (A : ℝ≥0) {s t : ℝ} (hst : s < t)
    (lam₀ : ℝ≥0∞) (hlam₀ : lam₀ ≠ ⊤) :
    ENNReal.ofReal (((A : ℝ) * (gradientLevel d s t lam₀).toNNReal) ^ m) =
      ENNReal.ofReal ((t - s)⁻¹ ^ (d * m)) *
        (ENNReal.ofReal (((A : ℝ) * (2 * (5 : ℝ) ^ d * 200 ^ d)) ^ m) * lam₀ ^ m) := by
  have ht : 0 < t - s := sub_pos.mpr hst
  change ENNReal.ofReal (((A : ℝ) * (gradientLevel d s t lam₀).toReal) ^ m) = _
  rw [gradientLevel, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  let P : ℝ := (A : ℝ) * (2 * (5 : ℝ) ^ d * 200 ^ d)
  have he : (A : ℝ) * (2 * (5 : ℝ) ^ d * (200 / (t - s)) ^ d * lam₀.toReal) =
      (P * (t - s)⁻¹ ^ d) * lam₀.toReal := by
    rw [div_eq_mul_inv, mul_pow]
    dsimp [P]
    ring
  rw [he, mul_pow, mul_pow, ← pow_mul,
    ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (by positivity : 0 ≤ P) _)
      (pow_nonneg (inv_nonneg.mpr ht.le) _)),
    ENNReal.ofReal_mul (pow_nonneg (by positivity : 0 ≤ P) _),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlam₀]
  rw [mul_assoc (ENNReal.ofReal (P ^ m))]
  exact mul_left_comm (ENNReal.ofReal (P ^ m)) (ENNReal.ofReal ((t - s)⁻¹ ^ (d * m))) (lam₀ ^ m)

private theorem moment_for_fixed_exponent (m : ℕ) (hm : 1 < m) (hmd : m ≤ 2 * d)
    (A gamma : ℝ≥0) (hA : 1 ≤ A) (hg : 0 < gamma) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C ≠ ⊤ ∧
    ∀ (N : Vec d → ℝ≥0∞) (H : Vec d → ℝ) (_hN : Measurable N)
      (y : Vec d) (R : ℝ) (_hR : 0 < R) (lam₀ : ℝ≥0∞) (_hlam₀ : lam₀ ≠ ⊤),
    let B := fun s : ℝ => eBall y (s * R)
    let M := forcingMaximal (B 2) H
    MemLp H (2 * (m : ℝ≥0∞)) (volume.restrict (B 2)) →
    (∀ s t : ℝ, 3 / 2 ≤ s → s < t → t ≤ 2 → ∀ lam : ℝ≥0,
      gradientLevel d s t lam₀ ≤ (lam : ℝ≥0∞) →
      volume (B s ∩ {x | (A : ℝ≥0∞) * lam < N x}) ≤
        (4 * (A : ℝ≥0∞) ^ (2 * d))⁻¹ * volume (B t ∩ {x | (lam : ℝ≥0∞) < N x}) +
          volume (B 2 ∩ {x | (gamma : ℝ≥0∞) * lam < M x})) →
    (∫⁻ x in B (3 / 2), (N x) ^ m) ≤
      C * (volume (B 2) * lam₀ ^ m + ∫⁻ x in B 2, ENNReal.ofReal (H x ^ (2 * m))) := by
  have hd : 0 < d := by omega
  obtain ⟨C₀, hC₀, hC₀top, hhole⟩ := hole_filling_gradient (d * m) (Nat.mul_pos hd (by omega))
  let D₀ := ENNReal.ofReal (((A : ℝ) * (2 * (5 : ℝ) ^ d * 200 ^ d)) ^ m)
  let E₀ := (A : ℝ≥0∞) ^ m * ((gamma : ℝ≥0∞) ^ m)⁻¹ *
    ENNReal.ofReal ((2 : ℝ) ^ m * (3 : ℝ) ^ d * m / (m - 1))
  have hEtop : E₀ ≠ ⊤ := by
    dsimp [E₀]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
        (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hg.ne'))))
      ENNReal.ofReal_ne_top
  let K := max 1 (max D₀ E₀)
  have hK : 1 ≤ K := le_max_left _ _
  have hKtop : K ≠ ⊤ :=
    (max_lt_iff.mpr ⟨by norm_num, max_lt_iff.mpr ⟨ENNReal.ofReal_lt_top, lt_top_iff_ne_top.mpr hEtop⟩⟩).ne
  refine ⟨C₀ * K, by simpa only [one_mul] using mul_le_mul' hC₀ hK,
    ENNReal.mul_ne_top hC₀top hKtop, ?_⟩
  intro N H hN y R hR lam₀ hlam₀
  dsimp only
  intro hH hdist
  let B := fun s : ℝ => eBall y (s * R)
  let M := forcingMaximal (B 2) H
  let V := volume (B 2)
  let J := ∫⁻ x in B 2, ENNReal.ofReal (H x ^ (2 * m))
  have hVtop : V ≠ ⊤ := volume_eBall_ne_top y (by positivity)
  have hB (s : ℝ) : MeasurableSet (B s) := (isOpen_eBall y (s * R)).measurableSet
  have hM : Measurable M := measurable_uncenteredBallMaximal _
  have hMbound := forcing_moment_le hm (B 2) (hB 2) H hH
  have hMbound' : (∫⁻ x in B 2, M x ^ m) ≤
      ENNReal.ofReal ((2 : ℝ) ^ m * (3 : ℝ) ^ d * m / (m - 1)) * J := hMbound
  have hBV {s : ℝ} (hs : s ≤ 2) : volume (B s) ≤ V :=
    measure_mono fun _ hx => (show vecEuclideanNorm (_ - y) < s * R from hx).trans_le
      (mul_le_mul_of_nonneg_right hs hR.le)
  have hmR : 0 < (m : ℝ) := by positivity
  conv_lhs => simp only [← ENNReal.rpow_natCast (n := m)]
  apply lintegral_rpow_le_of_cappedENNReal (volume.restrict (B (3 / 2))) N hN hmR
  intro n
  let S : ℝ≥0 := (n + 1 : ℕ)
  let I (s : ℝ) := ∫⁻ x in B s, (min (N x) (S : ℝ≥0∞)) ^ m
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (cappedENNReal_nonneg _ _) hmR.le,
    ofReal_cappedENNReal, ENNReal.rpow_natCast]
  change I (3 / 2) ≤ C₀ * K * (V * lam₀ ^ m + J)
  have hc (s : ℝ) (_hs : 3 / 2 ≤ s) (ht : s < 2) : I s ≤ (S : ℝ≥0∞) ^ m * V := by
    refine (lintegral_mono (fun x => pow_le_pow_left' (min_le_right (N x) _) m)).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact mul_le_mul_right (hBV ht.le) _
  have hstep (s t : ℝ) (hs : 3 / 2 ≤ s) (hst : s < t) (ht : t ≤ 2) :
      I s ≤ (1 / 4 : ℝ≥0∞) * I t +
        (ENNReal.ofReal ((t - s)⁻¹ ^ (d * m)) * (D₀ * (V * lam₀ ^ m)) + E₀ * J) := by
    let L := (gradientLevel d s t lam₀).toNNReal
    have hL : (L : ℝ≥0∞) = gradientLevel d s t lam₀ := by
      apply ENNReal.coe_toNNReal
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlam₀
    have htail (u : ℝ) (hu : 0 < u) (hLu : (L : ℝ) ≤ u) :
        volume.restrict (B s) {x | ENNReal.ofReal ((A : ℝ) * u) < N x} ≤
          (4 * (A : ℝ≥0∞) ^ (2 * d))⁻¹ *
            volume.restrict (B t) {x | ENNReal.ofReal u < N x} +
          volume.restrict (B 2) {x | ENNReal.ofReal ((gamma : ℝ) * u) < M x} := by
      let v := Real.toNNReal u
      have hv : (v : ℝ) = u := Real.coe_toNNReal u hu.le
      have hLv : L ≤ v := by exact_mod_cast (hv.symm ▸ hLu)
      have hz := hdist s t hs hst ht v (hL ▸ ENNReal.coe_le_coe.mpr hLv)
      rw [Measure.restrict_apply (measurableSet_lt measurable_const hN),
        Measure.restrict_apply (measurableSet_lt measurable_const hN),
        Measure.restrict_apply (measurableSet_lt measurable_const hM)]
      rw [ENNReal.ofReal_mul A.coe_nonneg, ENNReal.ofReal_mul gamma.coe_nonneg, ← hv]
      simp only [ENNReal.ofReal_coe_nnreal]
      simpa only [inter_comm] using hz
    have hi := capped_moment_le_of_distribution (volume.restrict (B s)) (volume.restrict (B t))
      (volume.restrict (B 2)) N M hN hM A gamma L S hA hg hmR
      ((4 * (A : ℝ≥0∞) ^ (2 * d))⁻¹) htail
    simp only [ENNReal.rpow_natCast, Real.rpow_natCast, Measure.restrict_apply_univ] at hi
    have hAcast : ENNReal.ofReal ((A : ℝ) ^ m) = (A : ℝ≥0∞) ^ m := by
      rw [ENNReal.ofReal_pow A.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    have hgcast : ENNReal.ofReal ((gamma : ℝ) ^ m) = (gamma : ℝ≥0∞) ^ m := by
      rw [ENNReal.ofReal_pow gamma.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [hAcast, hgcast] at hi
    have hsmall : ENNReal.ofReal (((A : ℝ) * L) ^ m) * volume (B s) ≤
        ENNReal.ofReal ((t - s)⁻¹ ^ (d * m)) * (D₀ * (V * lam₀ ^ m)) := by
      refine (mul_le_mul_right (hBV (hst.le.trans ht)) _).trans_eq ?_
      rw [gradient_threshold_power A hst lam₀ hlam₀]
      dsimp only [D₀]
      ac_rfl
    have hlarge := mul_le_mul_left (gradient_contraction hA hmd) (I t)
    have hforce := mul_le_mul_right hMbound'
      ((A : ℝ≥0∞) ^ m * ((gamma : ℝ≥0∞) ^ m)⁻¹)
    rw [← mul_assoc] at hforce
    change _ ≤ E₀ * J at hforce
    exact hi.trans ((add_le_add (add_le_add hsmall hlarge) hforce).trans_eq (by ac_rfl))
  have hi := hhole I ((S : ℝ≥0∞) ^ m * V) (D₀ * (V * lam₀ ^ m)) (E₀ * J)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hVtop) hc hstep
  refine hi.trans ?_
  rw [mul_assoc C₀ K, mul_add K]
  exact mul_le_mul_right (add_le_add
    (mul_le_mul_left ((le_max_left D₀ E₀).trans (le_max_right 1 _)) _)
    (mul_le_mul_left ((le_max_right D₀ E₀).trans (le_max_right 1 _)) _)) _

/-- Integration of `e.grad.dist`, Section 8.
The constant is fixed before the exponent choice, the field, and the ball. -/
theorem gradient_moment_bound (hd : 3 ≤ d) (A gamma : ℝ≥0)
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
    (∫⁻ x in B (3 / 2), (N x) ^ m) ≤
      C * (volume (B 2) * lam₀ ^ m + ∫⁻ x in B 2, ENNReal.ofReal (H x ^ (2 * m))) := by
  have hA₁ : 1 ≤ A := by
    exact_mod_cast (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := d)).trans hA.le
  obtain ⟨C₁, h₁, h₁top, h₁bound⟩ :=
    moment_for_fixed_exponent (d := d) d (by omega) (by omega) A gamma hA₁ hg.1
  obtain ⟨C₂, _, h₂top, h₂bound⟩ :=
    moment_for_fixed_exponent (d := d) (2 * d) (by omega) le_rfl A gamma hA₁ hg.1
  refine ⟨max C₁ C₂, h₁.trans (le_max_left _ _),
    (max_lt_iff.mpr ⟨lt_top_iff_ne_top.mpr h₁top, lt_top_iff_ne_top.mpr h₂top⟩).ne, ?_⟩
  intro m hm f l H hf hl y R hR
  dsimp only
  intro hH hdist
  have htop : ballEnergy f y (2 * R) ≠ ⊤ := by
    unfold ballEnergy
    apply ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (volume_eBall_pos y (by positivity)).ne')
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn
      (ae_of_all _ fun x => vecNormSq_nonneg (f x))]
    exact ENNReal.ofReal_ne_top
  have hN := measurable_truncatedBallMaximal f l hl
  rcases (show m = d ∨ m = 2 * d from hm) with rfl | rfl
  · exact (h₁bound _ H hN y R hR _ htop hH hdist).trans (mul_le_mul_left (le_max_left _ _) _)
  · exact (h₂bound _ H hN y R hR _ htop hH hdist).trans (mul_le_mul_left (le_max_right _ _) _)

end IsotropicDrift.GoodLambda
