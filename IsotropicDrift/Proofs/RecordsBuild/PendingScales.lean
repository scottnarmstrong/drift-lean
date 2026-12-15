/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RecordsBuild.Lift
import IsotropicDrift.Proofs.RecordsBuild.ScaleSteps
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Foundations.Params.Caps
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Window
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two scale inequalities of the pending family (Section 13, Section 11)

At large base exponents:
* the vetoed candidates and the holes of stage `n` protrude from a base of a record of date at
  least `n - 3` by less than `.01 b_h`;
* the reach `3.2 A_n + 3.7 · 3 r_n^{-2.25τ} r_{n+1} ≤ r_{n+1}` of the pending regions.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem cSharp_nonneg' (S : ScaleParameters K α) : 0 ≤ K.cSharp α := by
  have ht := K.tau_pos S.one_lt_alpha
  have hsep : 0 ≤ K.rSep := (show 0 ≤ 24 * cRad d by unfold cRad; positivity).trans K.rSep_ge
  have hlog : 0 < Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
    Real.logb_pos (by norm_num) (by linarith only [K.two_le_cShell, hsep])
  unfold DimensionalConstants.cSharp
  positivity

/-- The first inequality, for one scale. -/
private theorem veto_scale (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (hd : 1 ≤ d)
    (C : ℝ) (hC : (12 * cRad d + 12) * (3 : ℝ) ^ (3.1 : ℝ) / 0.66 ≤ C)
    {n : ℕ} (hn : 3 ≤ n) (hCn : C ≤ S.r n ^ (0.16 * K.tau α)) :
    12 * (cRad d * S.r n ^ (1 - 1.76 * K.tau α)) +
        3.7 * (3 * (S.r (n - 1) ^ (-(2.25 * K.tau α)) * S.r n)) ≤
      0.01 * (66 * Real.sqrt d * S.r (n - 3)) := by
  have ht := K.tau_pos S.one_lt_alpha
  have hr1 := hierarchy_radius_one_le S n
  have hr0 : 0 < S.r (n - 3) := hierarchy_radius_pos S _
  set a := S.r n with ha
  have hX : 0 < a ^ (1 - 1.76 * K.tau α) := Real.rpow_pos_of_pos (by linarith only [hr1]) _
  have hold : S.r (n - 1) ^ (-(2.25 * K.tau α)) * a ≤ a ^ (1 - 1.76 * K.tau α) :=
    (recordsBuild_scale_old_radius_le S hm (by omega)).trans
      (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [ht]))
  have hsplit : a ^ (1 - 1.6 * K.tau α) =
      a ^ (0.16 * K.tau α) * a ^ (1 - 1.76 * K.tau α) := by
    rw [← Real.rpow_add (by linarith only [hr1])]
    congr 1
    ring
  have hthree := recordsBuild_scale_three_back S hn
  rw [hsplit] at hthree
  have hCX : C * a ^ (1 - 1.76 * K.tau α) ≤ (3 : ℝ) ^ (3.1 : ℝ) * S.r (n - 3) :=
    (mul_le_mul_of_nonneg_right hCn hX.le).trans hthree
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (3.1 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hmain : (12 * cRad d + 12) * a ^ (1 - 1.76 * K.tau α) ≤ 0.66 * S.r (n - 3) := by
    have h1 : (12 * cRad d + 12) * (3 : ℝ) ^ (3.1 : ℝ) * a ^ (1 - 1.76 * K.tau α) ≤
        0.66 * ((3 : ℝ) ^ (3.1 : ℝ) * S.r (n - 3)) := by
      have := mul_le_mul_of_nonneg_right hC hX.le
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)] at this
      nlinarith only [this, hCX]
    nlinarith only [h1, h3]
  have hsq : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hd
  have := mul_le_mul_of_nonneg_right hsq hr0.le
  nlinarith only [hmain, hold, this, hX, hr0]

/-- The cap `N_{n+8}` is a small multiple of `m_n`. -/
private theorem cap_le_m (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (n : ℕ) :
    (S.capN (n + 8) : ℝ) ≤ (2.66 * K.cSharp α + 1) * S.m n := by
  have ht := K.tau_pos S.one_lt_alpha
  have htm := hierarchy_tau_le (K := K) (α := α)
  have hc := (S.capN_lt hm (n + 4)).2
  rw [ScaleParameters.r, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hc
  have hit := recordsBuild_scale_m_iterate S n 4 (by norm_num)
  have hm40 : (40 : ℝ) ≤ S.m n := by exact_mod_cast hm.trans (recordsBuild_scale_base_le_m S _)
  have hq : (1 + K.tau α / 2) ^ 4 ≤ 1.02 := by
    have : (1 + K.tau α / 2) ^ 4 ≤ (1.004 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by linarith only [ht]) (by linarith only [htm]) 4
    exact this.trans (by norm_num)
  have hq3 : (1 + K.tau α / 2) ^ (4 - 1) ≤ 1.02 := by
    have : (1 + K.tau α / 2) ^ 3 ≤ (1.004 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith only [ht]) (by linarith only [htm]) 3
    exact this.trans (by norm_num)
  have h2 : (S.m (n + 4) : ℝ) ≤ 2 * S.m n := by
    have := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (S.m n))
    norm_num at hit hq3 ⊢
    nlinarith only [hit, this, hm40, hq3]
  have hcs := cSharp_nonneg' S
  have hh := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1.33 * K.cSharp α by positivity)
  nlinarith only [hc, hh, hm40, hcs]

/-- The second inequality, for one scale. -/
private theorem reach_scale (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (hd : 1 ≤ d)
    (C₁ C₃ : ℝ) (hC₁ : 1677 * Real.sqrt d * (2.66 * K.cSharp α + 1) ≤ C₁)
    (hC₃ : (23 : ℝ) ≤ C₃) (n : ℕ) (h₁ : C₁ ≤ S.r n ^ (0.25 * K.tau α))
    (h₂ : (S.m n : ℝ) ≤ S.r n ^ (0.0025 * K.tau α)) (h₃ : C₃ ≤ S.r n ^ (2.25 * K.tau α)) :
    3.2 * (262 * Real.sqrt d * (S.capN (n + 8) : ℝ) * S.r n) +
        3.7 * (3 * (S.r n ^ (-(2.25 * K.tau α)) * S.r (n + 1))) ≤ S.r (n + 1) := by
  have ht := K.tau_pos S.one_lt_alpha
  have hr1 := hierarchy_radius_one_le S n
  have hrp : 0 < S.r (n + 1) := hierarchy_radius_pos S _
  set a := S.r n with ha
  have hsq : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hd
  -- `r_{n+1} ≥ a^{τ/2} a`
  have hnext : a ^ (K.tau α / 2) * a ≤ S.r (n + 1) := by
    rw [ha, recordsBuild_scale_r_rpow S n, recordsBuild_scale_r_eq S n, recordsBuild_scale_r_eq S (n + 1), ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := recordsBuild_scale_m_step S n
    nlinarith only [this]
  have hcap := cap_le_m S hm n
  have hcs := cSharp_nonneg' S
  have hsqpos : 0 ≤ Real.sqrt d := by positivity
  -- first term
  have hterm : 3.2 * (262 * Real.sqrt d * (S.capN (n + 8) : ℝ) * a) ≤ 0.5 * (a ^ (K.tau α / 2) * a) := by
    have e1 : 3.2 * (262 * Real.sqrt d * (S.capN (n + 8) : ℝ) * a) ≤
        838.4 * Real.sqrt d * ((2.66 * K.cSharp α + 1) * S.m n) * a := by
      have := mul_le_mul_of_nonneg_left hcap (show 0 ≤ 838.4 * Real.sqrt d by positivity)
      nlinarith only [this, hr1]
    have e2 : 838.4 * Real.sqrt d * ((2.66 * K.cSharp α + 1) * S.m n) ≤
        0.5 * (a ^ (0.25 * K.tau α) * a ^ (0.0025 * K.tau α)) := by
      have h4 : 0 ≤ (2.66 * K.cSharp α + 1) := by positivity
      have e3 : 1677 * Real.sqrt d * (2.66 * K.cSharp α + 1) * (S.m n : ℝ) ≤
          a ^ (0.25 * K.tau α) * a ^ (0.0025 * K.tau α) :=
        mul_le_mul (hC₁.trans h₁) h₂ (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith only [hr1]) _)
      have h5 : 0 ≤ Real.sqrt d * (2.66 * K.cSharp α + 1) * (S.m n : ℝ) := by positivity
      nlinarith only [e3, h5]
    have e4 : a ^ (0.25 * K.tau α) * a ^ (0.0025 * K.tau α) ≤ a ^ (K.tau α / 2) := by
      rw [← Real.rpow_add (by linarith only [hr1])]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [ht])
    nlinarith only [e1, e2, e4, hr1, mul_le_mul_of_nonneg_right (e2.trans (mul_le_mul_of_nonneg_left e4 (by norm_num))) (show 0 ≤ a by linarith only [hr1])]
  -- second term
  have hterm2 : 3.7 * (3 * (a ^ (-(2.25 * K.tau α)) * S.r (n + 1))) ≤ 0.5 * S.r (n + 1) := by
    have hpow : a ^ (-(2.25 * K.tau α)) ≤ 1 / 23 := by
      rw [Real.rpow_neg (by linarith only [hr1])]
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (hC₃.trans h₃)
    nlinarith only [mul_le_mul_of_nonneg_right hpow hrp.le, hrp]
  nlinarith only [hterm, hterm2, hnext]

/-- The two scale inequalities of the pending family (the aliases `aRad`, `bRad` unfolded). -/
theorem pending_scales :
    ForParameters fun p : ConstructionParams d =>
      (∀ n : ℕ, 3 ≤ n →
        12 * (cRad d * p.S.r n ^ (1 - 1.76 * p.K.tau p.α)) +
            3.7 * (3 * (p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n)) ≤
          0.01 * (66 * Real.sqrt d * p.S.r (n - 3))) ∧
      ∀ n : ℕ, 3.2 * (262 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n) +
          3.7 * (3 * (p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1))) ≤ p.S.r (n + 1) := by
  apply forParameters_of_baseThreshold
  intro K E α hα hαd
  have hd := repair_dim_ge_three hα hαd
  have ht := K.tau_pos hα
  obtain ⟨M₁, H₁⟩ := ScaleParameters.eventually_const_le_r_rpow K hα
    ((12 * cRad d + 12) * (3 : ℝ) ^ (3.1 : ℝ) / 0.66) (show 0 < 0.16 * K.tau α by positivity)
  obtain ⟨M₂, H₂⟩ := ScaleParameters.eventually_const_le_r_rpow K hα
    (1677 * Real.sqrt d * (2.66 * K.cSharp α + 1)) (show 0 < 0.25 * K.tau α by positivity)
  obtain ⟨M₃, H₃⟩ := ScaleParameters.eventually_m_rpow_le_r_rpow K hα 1
    (show 0 < 0.0025 * K.tau α by positivity)
  obtain ⟨M₄, H₄⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 23
    (show 0 < 2.25 * K.tau α by positivity)
  refine ⟨max 40 (max M₁ (max M₂ (max M₃ M₄))), fun S hS η Lam _ _ => ?_⟩
  have h40 : 40 ≤ S.mBase := (le_max_left _ _).trans hS
  have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans hS)
  have h2 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hS))
  have h3 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hS)))
  have h4 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hS)))
  refine ⟨fun n hn => veto_scale S h40 (by omega) _ le_rfl hn (H₁ S h1 n), fun n => ?_⟩
  refine reach_scale S h40 (by omega) _ 23 le_rfl le_rfl n (H₂ S h2 n) ?_ (H₄ S h4 n)
  simpa only [Real.rpow_one] using H₃ S h3 n

end IsotropicDrift.Construction

end
