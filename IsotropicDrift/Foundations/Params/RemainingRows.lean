/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Params.Sums
import IsotropicDrift.Foundations.Scales.Threshold
import IsotropicDrift.Foundations.Scales.Entrance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Further thresholds in the Appendix A table

The constants entering these bounds are chosen before the base exponent.
-/

public section

namespace IsotropicDrift.ScaleParameters

open Filter
open scoped Topology

variable {d : ℕ} (K : DimensionalConstants d) {α : ℝ}

private theorem shifted_eq (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [mShifted, Scales.exponent, ih]

private theorem base_le (S : ScaleParameters K α) (n : ℕ) : S.mBase ≤ S.m n := by
  rw [m, shifted_eq K]
  exact (Nat.le_add_right _ _).trans
    (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase (n + 2))

private theorem m_one (S : ScaleParameters K α) (n : ℕ) : (1 : ℝ) ≤ S.m n :=
  Nat.one_le_cast.mpr (S.one_le_mBase.trans (base_le K S n))

private theorem m_next_le (S : ScaleParameters K α) (n : ℕ) :
    (S.m (n + 1) : ℝ) ≤ 3 * S.m n := by
  have h := (Scales.exponent_step_bounds (m₀ := S.mBase) (K.tau_pos S.one_lt_alpha).le (n + 2)).2
  have hm : (1 : ℝ) ≤ S.m n := m_one K S n
  have hτ := K.tau_bounds (α := α) |>.1
  simp only [m, shifted_eq K] at hm ⊢
  have hh := mul_le_mul_of_nonneg_right (show 1 + K.tau α / 2 ≤ 2 by linarith only [hτ])
    (Nat.cast_nonneg (α := ℝ) (Scales.exponent (K.tau α) S.mBase (n + 2)))
  linarith only [h, hh, hm]

private theorem m_offset_le (S : ScaleParameters K α) (n j : ℕ) :
    (S.m (n + j) : ℝ) ≤ (3 : ℝ) ^ j * S.m n := by
  induction j with
  | zero => simp only [Nat.add_zero, pow_zero, one_mul, le_refl]
  | succ j ih =>
    rw [pow_succ, mul_assoc, mul_left_comm]
    exact (m_next_le K S (n + j)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

private theorem cSharp_bounds (hα : 1 < α) : 0 < K.cSharp α ∧ K.cSharp α ≤ 1 := by
  have ht := K.tau_pos hα
  have htmax := K.tau_bounds (α := α) |>.1
  have hr : 0 ≤ K.rSep := le_trans (by rw [cRad]; positivity) K.rSep_ge
  have hD : 3 ≤ 30 * (2 * K.cShell + 4 * K.rSep + 4) := by
    linarith only [K.two_le_cShell, hr]
  have hl : 1 ≤ Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) := by
    rw [← Real.logb_self_eq_one (show 1 < (3 : ℝ) by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hD
  have hp : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  unfold DimensionalConstants.cSharp
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  have hh := mul_le_mul hp hl (by norm_num : 0 ≤ (1 : ℝ)) (by positivity)
  linarith only [hh, htmax]

private theorem cap_le_m (S : ScaleParameters K α) (j : ℕ) :
    (S.capN j : ℝ) ≤ S.m (j + 1) := by
  have hc := (cSharp_bounds K S.one_lt_alpha).2
  rw [capN]
  exact Nat.cast_le.mpr (Nat.ceil_le.mpr
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) _)))

private theorem cap_one (S : ScaleParameters K α) (n : ℕ) : 1 ≤ S.capN n := by
  have hp := mul_pos (cSharp_bounds K S.one_lt_alpha).1
    (zero_lt_one.trans_le (m_one K S (n + 1)))
  rw [capN]
  exact Nat.one_le_iff_ne_zero.mpr (by
    intro h
    have hh := Nat.le_ceil (K.cSharp α * (S.m (n + 1) : ℝ))
    rw [h, Nat.cast_zero] at hh
    exact (not_le_of_gt hp) hh)

private theorem log_r_le (S : ScaleParameters K α) (n : ℕ) :
    Real.log (S.r n) ≤ 2 * S.m n := by
  rw [r, Real.log_pow, mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)

private theorem log_r_nonneg (S : ScaleParameters K α) (n : ℕ) : 0 ≤ Real.log (S.r n) := by
  exact Real.log_nonneg (by unfold r; exact one_le_pow₀ (by norm_num))

private theorem pow_product (hα : 1 < α) (B p : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ,
      B * (S.m n : ℝ) ^ p ≤ S.r n ^ s := by
  obtain ⟨M, HM⟩ := eventually_const_le_r_rpow K hα B (half_pos hs)
  obtain ⟨N, HN⟩ := eventually_m_rpow_le_r_rpow K hα p (half_pos hs)
  refine ⟨max M N, fun S hm n => ?_⟩
  have hr : 0 < S.r n := by unfold r; positivity
  calc
    _ ≤ S.r n ^ (s / 2) * S.r n ^ (s / 2) :=
      mul_le_mul (HM S ((le_max_left _ _).trans hm) n) (HN S ((le_max_right _ _).trans hm) n)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hr.le _)
    _ = _ := by rw [← Real.rpow_add hr, add_halves]

private theorem eventually_tsum_le {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase →
      (∑' n : ℕ, S.r n ^ (-s)) ≤ v := by
  let q := (3 : ℝ) ^ (-s)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)
  have hq' : -1 < q := (by norm_num : (-1 : ℝ) < 0).trans_le (Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) _)
  have hvq : 0 < v * (1 - q) := mul_pos hv (sub_pos.mpr hq)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop_of_base_lt_one q hq' hq).eventually (gt_mem_nhds hvq))
  obtain ⟨M, hM⟩ := exists_nat_ge T
  refine ⟨M, fun S hm => (S.tsum_r_rpow_neg_le hs).trans ?_⟩
  have h := hT (S.mBase : ℝ) (hM.trans (Nat.cast_le.mpr hm))
  apply (div_le_iff₀ (sub_pos.mpr hq)).mpr
  change q ^ (S.mBase : ℝ) < _ at h
  rw [show -(S.mBase : ℝ) * s = -s * (S.mBase : ℝ) by ring,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  exact h.le

/-- The separation and both volume thresholds in Appendix A and Section 7. -/
theorem eventually_generation_thresholds (hd : 3 ≤ d) (hα : 1 < α)
    {gStar vStar : ℝ} (hg : 0 < gStar) (hv : 0 < vStar) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ _n : ℕ,
      S.r 0 ^ (-(K.tau α / 4)) ≤ (10 : ℝ) ^ (-100 : ℝ) * K.rSep ^ (-2 : ℝ) ∧
      2 * cRad d * Construction.cAttach d * S.r 0 ^ (-(K.tau α / 4)) ≤ gStar ∧
      (∑' n : ℕ, S.r n ^ (-(K.tau α / 16))) ≤ 1 / 10 ^ 3 ∧
      (∑' n : ℕ, S.r n ^ (-((d : ℝ) * K.tau α / 8))) ≤ vStar := by
  have ht := K.tau_pos hα
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hrad : 0 < cRad d := by unfold cRad; positivity
  have hr : 0 < K.rSep := (mul_pos (by norm_num) hrad).trans_le K.rSep_ge
  let B := (10 : ℝ) ^ (-100 : ℝ) * K.rSep ^ (-2 : ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨M₁, H₁⟩ := eventually_const_le_r_rpow K hα B⁻¹
    (show 0 < K.tau α / 4 by positivity)
  obtain ⟨M₂, H₂⟩ := eventually_const_le_r_rpow K hα
    (2 * cRad d * Construction.cAttach d / gStar) (show 0 < K.tau α / 4 by positivity)
  obtain ⟨M₃, H₃⟩ := eventually_tsum_le K (show 0 < K.tau α / 16 by positivity)
    (show 0 < (1 : ℝ) / 10 ^ 3 by norm_num)
  obtain ⟨M₄, H₄⟩ := eventually_tsum_le K (show 0 < (d : ℝ) * K.tau α / 8 by positivity) hv
  refine ⟨max (max M₁ M₂) (max M₃ M₄), fun S hm _ => ?_⟩
  have h₁ := H₁ S ((le_max_left _ _).trans ((le_max_left _ _).trans hm)) 0
  have h₂ := H₂ S ((le_max_right _ _).trans ((le_max_left _ _).trans hm)) 0
  have hp : 0 < S.r 0 := by unfold r; positivity
  rw [Real.rpow_neg hp.le]
  refine ⟨?_, ?_, H₃ S ((le_max_left _ _).trans ((le_max_right _ _).trans hm)),
    H₄ S ((le_max_right _ _).trans ((le_max_right _ _).trans hm))⟩
  · simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hB) h₁
  · rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
      (by simpa only [mul_comm gStar] using (div_le_iff₀ hg).mp h₂)

/-- The counting threshold in Appendix A, with (k=n+9). -/
theorem eventually_count_cap (hα : 1 < α) (Ccount : ℝ) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      Ccount * (20 + (S.capN (n + 12) : ℝ)) ≤ S.r n ^ (K.tau α / 100) := by
  have ht := K.tau_pos hα
  obtain ⟨M, H⟩ := pow_product K hα (max 0 Ccount * (20 + (3 : ℝ) ^ (13 : ℕ))) 1
    (show 0 < K.tau α / 100 by positivity)
  refine ⟨M, fun S hm n => le_trans ?_ (H S hm n)⟩
  rw [Real.rpow_one]
  have h := (cap_le_m K S (n + 12)).trans (m_offset_le K S n 13)
  have hM : 0 ≤ max 0 Ccount := le_max_left _ _
  calc
    _ ≤ max 0 Ccount * (20 + (S.capN (n + 12) : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ max 0 Ccount * ((20 + (3 : ℝ) ^ (13 : ℕ)) * S.m n) :=
      mul_le_mul_of_nonneg_left (by linarith only [h, m_one K S n]) hM
    _ = _ := by ring

/-- The cubic bound in Appendix A. -/
theorem eventually_probability_cubic (hd : 3 ≤ d) (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      3 * (d : ℝ) * (S.m (n + 1) : ℝ) ^ 3 ≤ S.r n ^ K.delta1 α := by
  have ht := K.tau_pos hα
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hδ : 0 < K.delta1 α := by rw [K.delta1_eq]; positivity
  obtain ⟨M, H⟩ := pow_product K hα (81 * d) 3 hδ
  refine ⟨M, fun S hm n => le_trans ?_ (H S hm n)⟩
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ 3 * (d : ℝ) * (3 * (S.m n : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (m_next_le K S n) 3)
        (by positivity)
    _ = _ := by ring

/-- The volume-fraction part of the contraction threshold in Appendix A. -/
theorem eventually_contraction_fraction (hd : 3 ≤ d) (hα : 1 < α) (C₁ C : ℝ) (hC₁ : 0 < C₁) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ _n : ℕ,
      let f := ∑' n : ℕ, S.r n ^ (-((d : ℝ) * K.tau α / 8))
      C₁ * (f ^ min (1 / 2 : ℝ) (2 / d) + C * f) ≤ 1 / 8 := by
  let p := min (1 / 2 : ℝ) (2 / d)
  let B := max 0 C
  let B₁ := max 0 C₁
  let F := fun x : ℝ => B₁ * (x ^ p + B * x)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ht := K.tau_pos hα
  have hp : 0 < p := lt_min (by norm_num) (by positivity)
  have hc : ContinuousAt F (0 : ℝ) :=
    continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (.inr hp.le)).add
      (continuousAt_const.mul continuousAt_id))
  have hf0 : F 0 = 0 := by simp [F, Real.zero_rpow hp.ne']
  have hev : ∀ᶠ x : ℝ in 𝓝 0, F x < 1 / 8 :=
    hc.tendsto.eventually (gt_mem_nhds (show F 0 < 1 / 8 by rw [hf0]; norm_num))
  obtain ⟨v, hv, hvF⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨M, HM⟩ := eventually_tsum_le K (show 0 < (d : ℝ) * K.tau α / 8 by positivity)
    (half_pos hv)
  refine ⟨M, fun S hm _ => ?_⟩
  let f := ∑' n : ℕ, S.r n ^ (-((d : ℝ) * K.tau α / 8))
  change C₁ * (f ^ p + C * f) ≤ 1 / 8
  have hf : 0 ≤ f := tsum_nonneg (fun n => Real.rpow_nonneg (by unfold r; positivity) _)
  have hf' : F f < 1 / 8 := by
    apply hvF
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hf]
    exact (HM S hm).trans_lt (half_lt_self hv)
  have hB : C ≤ B := le_max_right _ _
  have hB₁ : C₁ ≤ B₁ := le_max_right _ _
  have hsum : 0 ≤ f ^ p + B * f :=
    add_nonneg (Real.rpow_nonneg hf _) (mul_nonneg (le_max_left _ _) hf)
  exact (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hB hf) _)
    hC₁.le).trans ((mul_le_mul_of_nonneg_right hB₁ hsum).trans hf'.le)

/-- The separation and attachment scale inequalities in Appendix A. -/
theorem eventually_attachment_scale (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      6 * K.rSep ≤ S.r n ^ (0.01 * K.tau α) ∧
      400 * Construction.cAttach d ≤ S.r n ^ (0.05 * K.tau α) := by
  have ht := K.tau_pos hα
  obtain ⟨M, HM⟩ := eventually_const_le_r_rpow K hα (6 * K.rSep)
    (show 0 < 0.01 * K.tau α by positivity)
  obtain ⟨N, HN⟩ := eventually_const_le_r_rpow K hα (400 * Construction.cAttach d)
    (show 0 < 0.05 * K.tau α by positivity)
  exact ⟨max M N, fun S hm n =>
    ⟨HM S ((le_max_left _ _).trans hm) n, HN S ((le_max_right _ _).trans hm) n⟩⟩

/-- The prefactor of the energy estimates, Appendix A and Section 12. -/
theorem eventually_energy_prefactor (hα : 1 < α) (C Cd : ℝ) (hC : 0 < C) (hCd : 1 ≤ Cd) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      C * Cd ^ (n + 2) * (S.capN (n + 8) : ℝ) ^ C * Real.log (S.r n) ≤
        S.r n ^ (K.tau α / 100) := by
  have ht := K.tau_pos hα
  have hCd0 := zero_lt_one.trans_le hCd
  let A := (3 : ℝ) ^ (9 : ℕ)
  obtain ⟨M, HM⟩ := pow_product K hα (C * Cd * A ^ C * 2) (C + 1)
    (show 0 < K.tau α / 200 by positivity)
  obtain ⟨N, HN⟩ := eventually_stage_pow_le_r_rpow K hα Cd
    (show 0 < K.tau α / 200 by positivity)
  refine ⟨max M N, fun S hm n => ?_⟩
  have hr : 0 < S.r n := by unfold r; positivity
  have hN := HN S ((le_max_right _ _).trans hm) n
  have hM := HM S ((le_max_left _ _).trans hm) n
  have hcap := (cap_le_m K S (n + 8)).trans (m_offset_le K S n 9)
  have hc := Real.rpow_le_rpow (Nat.cast_nonneg _) hcap hC.le
  have hl := log_r_le K S n
  have hm0 : 0 ≤ (S.m n : ℝ) := Nat.cast_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ C * Cd ^ (n + 2) * (A * S.m n) ^ C * (2 * S.m n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hl
        (log_r_nonneg K S n)
        (mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg hA hm0) _))
    _ = (C * Cd * A ^ C * 2 * (S.m n : ℝ) ^ (C + 1)) * Cd ^ (n + 1) := by
      rw [Real.mul_rpow hA hm0, Real.rpow_add (zero_lt_one.trans_le (m_one K S n)),
        Real.rpow_one, show n + 2 = (n + 1) + 1 by rfl, pow_succ]
      ring
    _ ≤ S.r n ^ (K.tau α / 200) * S.r n ^ (K.tau α / 200) :=
      mul_le_mul hM hN (pow_nonneg hCd0.le _) (Real.rpow_nonneg hr.le _)
    _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring

/-- The reach condition of Appendix A, with (A_h,b_h) from Section 13. -/
theorem eventually_record_reach (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ h : ℕ,
      262 * Real.sqrt d * (S.capN (h + 8) : ℝ) * S.r h + 3 * (66 * Real.sqrt d * S.r h) <
        S.r (h + 1) / 100 := by
  have ht := K.tau_pos hα
  let B := 46001 * Real.sqrt d * (3 : ℝ) ^ (9 : ℕ) + 1
  obtain ⟨M, HM⟩ := pow_product K hα B 1 (half_pos ht)
  refine ⟨max 40 M, fun S hm n => ?_⟩
  have hr : 0 < S.r n := by unfold r; positivity
  have ha := ((Scales.entrance_a ht K.tau_bounds.1 ((le_max_left _ _).trans hm)).1 (n + 2)).1
  have hle := (Scales.exponent_strictMono ht S.one_le_mBase).monotone (Nat.le_succ (n + 2))
  rw [Scales.radius, Scales.scaleRatio, pow_sub₀ (3 : ℝ) (by norm_num) hle] at ha
  have ha' : S.r n ^ (K.tau α / 2) ≤ S.bigL n := by
    simpa only [r, m, shifted_eq K, bigL, div_eq_mul_inv] using ha
  have hc := (cap_le_m K S (n + 8)).trans (m_offset_le K S n 9)
  have hcone : (1 : ℝ) ≤ S.capN (n + 8) := Nat.one_le_cast.mpr (cap_one K S _)
  have h := HM S ((le_max_right _ _).trans hm) n
  rw [Real.rpow_one] at h
  have hL := h.trans ha'
  unfold bigL at hL
  have hL' := (le_div_iff₀ hr).mp hL
  have hpb : 46000 * Real.sqrt d * (S.capN (n + 8) : ℝ) < B * S.m n := by
    have h₁ := mul_le_mul_of_nonneg_left hc (show 0 ≤ 46000 * Real.sqrt d by positivity)
    have h₂ := Real.sqrt_nonneg (d : ℝ)
    dsimp [B]
    nlinarith only [h₁, mul_nonneg h₂ (Nat.cast_nonneg (α := ℝ) (S.m n)), m_one K S n]
  have hraw : 100 * (262 * Real.sqrt d * (S.capN (n + 8) : ℝ) + 3 * (66 * Real.sqrt d)) ≤
      46000 * Real.sqrt d * (S.capN (n + 8) : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hcone (Real.sqrt_nonneg (d : ℝ))
    linarith only [hh]
  apply (lt_div_iff₀ (by norm_num)).mpr
  have hh := mul_lt_mul_of_pos_right (hraw.trans_lt hpb) hr
  linarith only [hh, hL']

/-- The Gaussian absorption in Appendix A. -/
theorem eventually_separation_gaussian (hd : 3 ≤ d) (hα : 1 < α) (C : ℝ) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ h : ℕ,
      C * (2 : ℝ) ^ K.upsilon α * S.r h ^ (1.33 * (d : ℝ)) * Real.exp (-(S.m h : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) * S.r h ^ (-7 * (K.upsilon α : ℝ) * K.delta1 α / 8) := by
  have ht := K.tau_pos hα
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hδ : 0 < K.delta1 α := by rw [K.delta1_eq]; positivity
  let p := 7 * (K.upsilon α : ℝ) * K.delta1 α / 8
  let B := 1 + 1.33 * (d : ℝ) + p
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hp, hd']
  obtain ⟨M, HM⟩ := Scales.entrance_b (K.tau α) ht K.tau_bounds.1 B 1 hB zero_lt_one le_rfl
  obtain ⟨N, HN⟩ := eventually_const_le_r_rpow K hα (2 * C * (2 : ℝ) ^ K.upsilon α)
    (show 0 < (1 : ℝ) by norm_num)
  refine ⟨max M N, fun S hm n => ?_⟩
  have hr : 0 < S.r n := by unfold r; positivity
  have hx := (HM S.mBase ((le_max_left _ _).trans hm) (n + 2)).2
  have hBexp : S.r n ^ B ≤ Real.exp ((S.m n : ℝ) ^ 2) := by
    simpa only [r, m, shifted_eq K, Scales.radius, one_mul] using hx
  have hC := HN S ((le_max_right _ _).trans hm) n
  rw [Real.rpow_one] at hC
  have hre : Real.exp (-(S.m n : ℝ) ^ 2) = (Real.exp ((S.m n : ℝ) ^ 2))⁻¹ :=
    Real.exp_neg _
  have hmul :
      (C * (2 : ℝ) ^ K.upsilon α * S.r n ^ (1.33 * (d : ℝ)) *
        Real.exp (-(S.m n : ℝ) ^ 2)) * (2 * S.r n ^ p) ≤ 1 := by
    calc
      _ = (2 * C * (2 : ℝ) ^ K.upsilon α) * S.r n ^ (1.33 * (d : ℝ) + p) *
          (Real.exp ((S.m n : ℝ) ^ 2))⁻¹ := by rw [hre, Real.rpow_add hr]; ring
      _ ≤ S.r n * S.r n ^ (1.33 * (d : ℝ) + p) * (Real.exp ((S.m n : ℝ) ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr.le _))
          (inv_nonneg.mpr (Real.exp_nonneg _))
      _ ≤ _ := by
        have he : S.r n ^ B = S.r n * S.r n ^ (1.33 * (d : ℝ) + p) := by
          rw [show B = 1 + (1.33 * (d : ℝ) + p) by dsimp [B]; ring,
            Real.rpow_add hr, Real.rpow_one]
        rw [← he, ← div_eq_mul_inv]
        exact (div_le_one (Real.exp_pos _)).mpr hBexp
  have hf := (le_div_iff₀ (show 0 < 2 * S.r n ^ p by positivity)).mpr hmul
  rw [div_mul_eq_div_div, div_eq_mul_inv (1 / 2 : ℝ), ← Real.rpow_neg hr.le] at hf
  rw [show -7 * (K.upsilon α : ℝ) * K.delta1 α / 8 = -p by dsimp [p]; ring]
  exact hf

private theorem base_step_le (S : ScaleParameters K α) (j : ℕ) :
    (S.mShifted (j + 1) : ℝ) ≤ 3 * S.mShifted j := by
  have ht := K.tau_pos S.one_lt_alpha
  have h := (Scales.exponent_step_bounds (m₀ := S.mBase) ht.le j).2
  have hbase := (Nat.le_add_right _ _).trans (Scales.base_add_le_exponent ht S.one_le_mBase j)
  have hm : (1 : ℝ) ≤ Scales.exponent (K.tau α) S.mBase j :=
    Nat.one_le_cast.mpr (S.one_le_mBase.trans hbase)
  have hτ := K.tau_bounds (α := α) |>.1
  rw [shifted_eq K, shifted_eq K]
  have hh := mul_le_mul_of_nonneg_right (show 1 + K.tau α / 2 ≤ 2 by linarith only [hτ])
    (Nat.cast_nonneg (α := ℝ) (Scales.exponent (K.tau α) S.mBase j))
  linarith only [h, hh, hm]

/-- The stage-zero exponential inequality in Appendix A. -/
theorem eventually_stagezero_exponential (hd : 3 ≤ d) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ _n : ℕ,
      6 * (3 : ℝ) ^ d * (2 * (d : ℝ)) ^ 2 * (5 * S.r 0) ^ d *
        Real.exp (-2 * ((3 : ℝ) ^ S.mBase) ^ (1 / 2 : ℝ)) ≤
        (1 / 2 : ℝ) * Real.exp (-(S.m 0 : ℝ) ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let D := 12 * (3 : ℝ) ^ d * (2 * (d : ℝ)) ^ 2 * (5 : ℝ) ^ d
  have hD : 0 < D := by dsimp [D]; positivity
  let l := Real.log 3 / 2
  have hl : 0 < l := half_pos (Real.log_pos (by norm_num))
  let B := max 0 (Real.log D) + 18 * (d : ℝ) + 81
  have hB := (tendsto_atTop_atTop.mp (tendsto_exp_mul_div_rpow_atTop 2 l hl)) B
  obtain ⟨T, hT⟩ := hB
  obtain ⟨M, hM⟩ := exists_nat_ge T
  refine ⟨M, fun S hm _ => ?_⟩
  have hmB : (1 : ℝ) ≤ S.mBase := Nat.one_le_cast.mpr S.one_le_mBase
  have hm0 := (base_step_le K S 1).trans
    (mul_le_mul_of_nonneg_left (base_step_le K S 0) (by norm_num))
  change (S.m 0 : ℝ) ≤ 3 * (3 * (S.mBase : ℝ)) at hm0
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (S.m 0)) hm0 2
  have hlog := log_r_le K S 0
  have hre : ((3 : ℝ) ^ S.mBase) ^ (1 / 2 : ℝ) = Real.exp (l * S.mBase) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    dsimp [l]
    ring_nf
  have hr : 0 < S.r 0 := by unfold r; positivity
  have hx := hT (S.mBase : ℝ) (hM.trans (Nat.cast_le.mpr hm))
  rw [Real.rpow_two] at hx
  have hxp := (le_div_iff₀ (show 0 < (S.mBase : ℝ) ^ 2 by positivity)).mp hx
  have hbaseSq : (S.mBase : ℝ) ≤ (S.mBase : ℝ) ^ 2 := by
    simpa only [one_mul, pow_two] using
      mul_le_mul_of_nonneg_right hmB (Nat.cast_nonneg (α := ℝ) S.mBase)
  have hlogs : Real.log D + d * Real.log (S.r 0) + (S.m 0 : ℝ) ^ 2 ≤
      B * (S.mBase : ℝ) ^ 2 := by
    have hdlog := mul_le_mul_of_nonneg_left hlog hd'.le
    have hdm := mul_le_mul_of_nonneg_left hm0 (show 0 ≤ 2 * (d : ℝ) by positivity)
    have hdB := mul_le_mul_of_nonneg_left hbaseSq (show 0 ≤ 18 * (d : ℝ) by positivity)
    have hlB := mul_le_mul_of_nonneg_left (hmB.trans hbaseSq)
      (show 0 ≤ max 0 (Real.log D) from le_max_left _ _)
    dsimp [B]
    nlinarith only [hdlog, hdm, hsq, hdB, hlB, le_max_right 0 (Real.log D)]
  have hfinal : D * S.r 0 ^ d * Real.exp (-2 * Real.exp (l * S.mBase)) ≤
      Real.exp (-(S.m 0 : ℝ) ^ 2) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_mul (mul_pos hD (pow_pos hr _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hD.ne' (pow_pos hr _).ne', Real.log_pow, Real.log_exp, Real.log_exp]
    linarith only [hlogs, hxp, Real.exp_pos (l * S.mBase)]
  rw [hre, mul_pow, mul_comm (1 / 2 : ℝ), ← div_eq_mul_one_div]
  apply (le_div_iff₀ (by norm_num)).mpr
  convert hfinal using 1
  dsimp [D]
  ring

end IsotropicDrift.ScaleParameters

end
