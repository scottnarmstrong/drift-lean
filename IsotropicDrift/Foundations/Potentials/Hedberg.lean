/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Potentials.Kernel
public import PDEFoundation.Measure.BallMaximalStrongNorm
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Hedberg's bound for the order-one potential

The near and far estimates and their optimization give the pointwise estimate
used in Section 4 of an earlier version, (E.3), of the paper.
-/

public section

namespace IsotropicDrift.Foundations.Potentials

open MeasureTheory Set PDE
open scoped ENNReal

variable {d : ℕ}

private theorem ball_mass_le (g : Vec d → ℝ) (x : Vec d) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in euclideanBall x r, ‖g y‖ₑ ≤
      (uncenteredBallMaximal g x * volume (euclideanBall (0 : Vec d) 1)) *
        ENNReal.ofReal (r ^ (d : ℝ)) := by
  let V := volume (euclideanBall x r)
  have hx : x ∈ euclideanBall x r := by
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hr
  have h := lintegralAverage_le_uncenteredBallMaximal g hr hx
  have hV : V * V⁻¹ = 1 := ENNReal.mul_inv_cancel (volume_euclideanBall_pos x hr).ne'
    (volume_euclideanBall_ne_top x hr.le)
  simp only [Real.enorm_eq_ofReal_abs]
  calc
    _ = V * (V⁻¹ * ∫⁻ y in euclideanBall x r, ENNReal.ofReal |g y|) := by
      rw [← mul_assoc, hV, one_mul]
    _ ≤ V * uncenteredBallMaximal g x := mul_le_mul_right h V
    _ = _ := by
      dsimp [V]
      rw [volume_euclideanBall_eq_unit_mul_of_pos x hr, Real.rpow_natCast]
      ac_rfl

/-- The order-one potential restricted to a ball about its pole is bounded by
its radius times EllipticRegularityLean's maximal function, as used in Section 5 of an earlier version. -/
theorem exists_lintegral_ball_rieszKernelOne_mul_enorm_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : Vec d → ℝ}, AEStronglyMeasurable g volume →
      ∀ (x : Vec d) (R : ℝ), 0 < R →
        ∫⁻ y in euclideanBall x R, ENNReal.ofReal (rieszKernelOne d (x - y)) * ‖g y‖ₑ ≤
          (ENNReal.ofReal C * uncenteredBallMaximal g x) * ENNReal.ofReal R := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let V := volume (euclideanBall (0 : Vec d) 1)
  refine ⟨V.toReal * (2 * (1 / 2 : ℝ) ^ (1 - (d : ℝ))), ?_, ?_⟩
  · exact mul_pos (volume_euclideanBall_toReal_pos _ one_pos)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
  intro g hg x R hR
  have h : (1 - (d : ℝ)) + d = 1 := sub_add_cancel _ _
  have hb := lintegral_ball_rpow_mul_le x hR (show 1 - (d : ℝ) < 0 by linarith)
    (by rw [h]; exact zero_lt_one) hg.enorm (uncenteredBallMaximal g x * V)
    (fun _ hr => ball_mass_le g x hr)
  rw [h, Real.rpow_one, Real.rpow_one] at hb
  refine hb.trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (volume_euclideanBall_ne_top _ zero_le_one)]
  have he : ((1 / 2 : ℝ) ^ (1 - (d : ℝ))) / (1 - 1 / 2) =
      2 * (1 / 2 : ℝ) ^ (1 - (d : ℝ)) := by ring
  rw [he]
  dsimp [V]
  ac_rfl

private theorem exists_far_bound (d : ℕ) (hd : 2 ≤ d) {h : ℝ} (hh : 1 < h) (hhd : h < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : Vec d → ℝ}, MemLp g (ENNReal.ofReal h) volume →
      ∀ (x : Vec d) (R : ℝ), 0 < R →
        ∫⁻ y in (euclideanBall x R)ᶜ, ENNReal.ofReal (rieszKernelOne d (x - y)) * ‖g y‖ₑ ≤
          (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal h) volume) *
            ENNReal.ofReal (R ^ (1 - (d : ℝ) / h)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hh0 : 0 < h := zero_lt_one.trans hh
  let p := h.conjExponent
  have hconj : h.HolderConjugate p := Real.HolderConjugate.conjExponent hh
  have hp : 0 < p := hconj.symm.pos
  have he : ((1 - (d : ℝ)) * p + d) / p = 1 - (d : ℝ) / h := by
    have he' : 1 / p = 1 - 1 / h := by
      have := hconj.inv_add_inv_eq_one
      rw [← one_div, ← one_div] at this
      linarith
    rw [add_div, mul_div_cancel_right₀ _ hp.ne', div_eq_mul_one_div (d : ℝ) p, he']
    ring
  have hneg : (1 - (d : ℝ)) * p + d < 0 := by
    refine neg_of_div_neg_left ?_ hp.le
    rw [he, sub_neg]
    exact (one_lt_div hh0).mpr hhd
  obtain ⟨C, hC, htail⟩ := exists_eLpNorm_compl_ball_radial_le d
    (show 1 - (d : ℝ) ≤ 0 by linarith) hp hneg
  refine ⟨C, hC, ?_⟩
  intro g hg x R hR
  let μ : Measure (Vec d) := volume.restrict (euclideanBall x R)ᶜ
  let k := fun y => rieszKernelOne d (x - y)
  have hk : AEStronglyMeasurable k μ :=
    (measurable_rieszKernelOne.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hg' : AEStronglyMeasurable g μ := hg.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj.symm hk.enorm hg'.enorm
  simp only [Pi.mul_apply] at hholder
  change ∫⁻ y, ENNReal.ofReal (k y) * ‖g y‖ₑ ∂μ ≤ _
  have hkn (y : Vec d) : ENNReal.ofReal (k y) = ‖k y‖ₑ :=
    (Real.enorm_eq_ofReal (rieszKernelOne_nonneg (x - y))).symm
  simp_rw [hkn]
  refine hholder.trans ?_
  have hn (f : Vec d → ℝ) (hf : AEStronglyMeasurable f μ) {a : ℝ} (ha : 0 < a) :
      (∫⁻ y, ‖f y‖ₑ ^ a ∂μ) ^ (1 / a) = eLpNorm f (ENNReal.ofReal a) μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal ha.le]
  rw [hn k hk hp, hn g hg' hh0]
  have ht := htail x R hR
  rw [he] at ht
  exact (mul_le_mul' ht (eLpNorm_mono_measure g Measure.restrict_le_self)).trans_eq (by
    rw [ENNReal.ofReal_mul hC.le]
    ac_rfl)

private theorem balance_powers {A B t : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) :
    let R := (B / A) ^ t
    A * R = A ^ (1 - t) * B ^ t ∧ B * R ^ (1 - 1 / t) = A ^ (1 - t) * B ^ t := by
  dsimp only
  have he : t * (1 - 1 / t) = t - 1 := by field_simp
  constructor
  · rw [Real.div_rpow hB.le hA.le, div_eq_mul_inv, ← Real.rpow_neg hA.le]
    calc
      _ = (A ^ (1 : ℝ) * A ^ (-t)) * B ^ t := by rw [Real.rpow_one]; ac_rfl
      _ = _ := by rw [← Real.rpow_add hA, sub_eq_add_neg]
  · rw [← Real.rpow_mul (div_nonneg hB.le hA.le), he, Real.div_rpow hB.le hA.le,
      div_eq_mul_inv, ← Real.rpow_neg hA.le, neg_sub]
    calc
      _ = A ^ (1 - t) * (B ^ (1 : ℝ) * B ^ (t - 1)) := by rw [Real.rpow_one]; ac_rfl
      _ = _ := by rw [← Real.rpow_add hB, show 1 + (t - 1) = t by ring]

private theorem le_balance {J : ℝ≥0∞} {A B C D t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (ht : 0 < t) (ht1 : t < 1)
    (hsplit : ∀ R > 0, J ≤ ENNReal.ofReal (C * (A * R) + D * (B * R ^ (1 - 1 / t)))) :
    J ≤ ENNReal.ofReal ((C + D) * (A ^ (1 - t) * B ^ t)) := by
  have hb (ε : ℝ) (hε : 0 < ε) :
      J ≤ ENNReal.ofReal ((C + D) * ((A + ε) ^ (1 - t) * (B + ε) ^ t)) := by
    have hA' : 0 < A + ε := by positivity
    have hB' : 0 < B + ε := by positivity
    let R := ((B + ε) / (A + ε)) ^ t
    have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hB' hA') _
    obtain ⟨h₁, h₂⟩ := balance_powers hA' hB' ht
    refine (hsplit R hR).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C * ((A + ε) * R) + D * ((B + ε) * R ^ (1 - 1 / t)) := by
        gcongr <;> linarith
      _ = _ := by rw [h₁, h₂, ← add_mul]
  have hcont : Continuous (fun ε : ℝ => (C + D) * ((A + ε) ^ (1 - t) * (B + ε) ^ t)) :=
    continuous_const.mul (((Real.continuous_rpow_const (sub_nonneg.mpr ht1.le)).comp
      (continuous_const.add continuous_id)).mul
      ((Real.continuous_rpow_const ht.le).comp (continuous_const.add continuous_id)))
  have hlim := (ENNReal.tendsto_ofReal (hcont.tendsto 0)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa only [add_zero] using ge_of_tendsto hlim
    (eventually_nhdsWithin_of_forall fun ε hε => hb ε hε)

private theorem lintegral_abs_potential_zero {g : Vec d → ℝ} (hg : g =ᵐ[volume] 0) (x : Vec d) :
    ∫⁻ y, ENNReal.ofReal (rieszKernelOne d (x - y)) * ‖g y‖ₑ = 0 := by
  rw [← lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [hg] with y hy
  change g y = 0 at hy
  simp [hy]

/-- Hedberg's pointwise inequality for the absolute order-one potential.
The extended-valued maximal function permits an all-points statement. -/
theorem exists_lintegral_rieszKernelOne_mul_enorm_le (d : ℕ) (hd : 2 ≤ d) {h : ℝ}
    (hh : 1 < h) (hhd : h < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : Vec d → ℝ}, MemLp g (ENNReal.ofReal h) volume →
      ∀ x : Vec d, (∫⁻ y, ENNReal.ofReal (rieszKernelOne d (x - y)) * ‖g y‖ₑ) ≤
        ENNReal.ofReal C * ((uncenteredBallMaximal g x) ^ (1 - h / d) *
          (eLpNorm g (ENNReal.ofReal h) volume) ^ (h / d)) := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hh0 : 0 < h := zero_lt_one.trans hh
  have ht : 0 < h / (d : ℝ) := div_pos hh0 hd0
  have ht1 : h / (d : ℝ) < 1 := (div_lt_one hd0).mpr hhd
  obtain ⟨C, hC, hnear⟩ := exists_lintegral_ball_rieszKernelOne_mul_enorm_le d hd
  obtain ⟨D, hD, hfar⟩ := exists_far_bound d hd hh hhd
  refine ⟨C + D, add_pos hC hD, ?_⟩
  intro g hg x
  let M := uncenteredBallMaximal g x
  let N := eLpNorm g (ENNReal.ofReal h) volume
  change _ ≤ ENNReal.ofReal (C + D) * (M ^ (1 - h / d) * N ^ (h / d))
  by_cases hN0 : N = 0
  · rw [lintegral_abs_potential_zero ((eLpNorm_eq_zero_iff (by positivity)).mp hN0) x]
    exact zero_le
  by_cases hM : M = ⊤
  · rw [hM, ENNReal.top_rpow_of_pos (sub_pos.mpr ht1),
      ENNReal.top_mul (by exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hN0) ht.le).ne'),
      ENNReal.mul_top (by positivity)]
    exact le_top
  have hN : N ≠ ⊤ := hg.eLpNorm_lt_top.ne
  have hsplit (R : ℝ) (hR : 0 < R) :
      (∫⁻ y, ENNReal.ofReal (rieszKernelOne d (x - y)) * ‖g y‖ₑ) ≤
        ENNReal.ofReal (C * (M.toReal * R) + D * (N.toReal * R ^ (1 - 1 / (h / d)))) := by
    rw [← lintegral_add_compl _ (isOpen_euclideanBall x R).measurableSet]
    refine (add_le_add (hnear hg.aestronglyMeasurable x R hR) (hfar hg x R hR)).trans_eq ?_
    have he : 1 / (h / (d : ℝ)) = d / h := by rw [one_div_div]
    rw [he, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hD.le,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hM, ENNReal.ofReal_toReal hN]
    simp only [M, N, mul_assoc]
  refine (le_balance ENNReal.toReal_nonneg ENNReal.toReal_nonneg hC.le hD.le ht ht1 hsplit).trans_eq ?_
  rw [ENNReal.ofReal_mul (add_nonneg hC.le hD.le),
    ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr ht1.le),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ht.le,
    ENNReal.ofReal_toReal hM, ENNReal.ofReal_toReal hN]

/-- Hedberg's pointwise bound for EllipticRegularityLean's signed Bochner potential. -/
theorem exists_enorm_rieszPotentialOne_le (d : ℕ) (hd : 2 ≤ d) {h : ℝ}
    (hh : 1 < h) (hhd : h < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : Vec d → ℝ}, MemLp g (ENNReal.ofReal h) volume →
      ∀ x : Vec d, ‖rieszPotentialOne g x‖ₑ ≤
        ENNReal.ofReal C * ((uncenteredBallMaximal g x) ^ (1 - h / d) *
          (eLpNorm g (ENNReal.ofReal h) volume) ^ (h / d)) := by
  obtain ⟨C, hC, hb⟩ := exists_lintegral_rieszKernelOne_mul_enorm_le d hd hh hhd
  refine ⟨C, hC, fun {g} hg x => ?_⟩
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simpa only [enorm_mul, Real.enorm_eq_ofReal (rieszKernelOne_nonneg _)] using hb hg x

end IsotropicDrift.Foundations.Potentials
