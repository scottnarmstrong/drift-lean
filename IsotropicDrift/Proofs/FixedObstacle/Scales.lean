/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Foundations.Scales.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Size and separation estimates for admissible lists
-/

public section

open Filter Set
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem one_le_cAttach (d : ℕ) : 1 ≤ cAttach d := by
  unfold cAttach mAttach
  apply one_le_pow₀
  linarith only [Real.sqrt_nonneg (2 * ((d : ℝ) + 1))]

theorem cRad_pos (d : ℕ) : 0 < cRad d := by
  unfold cRad
  positivity

private theorem tau_pos {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α) :
    0 < K.tau α := by
  unfold DimensionalConstants.tau
  exact lt_min (by norm_num) (lt_min (div_pos (sub_pos.mpr hα) (by norm_num))
    (div_pos K.gammaA_pos (by norm_num)))

private theorem tau_le {K : DimensionalConstants d} {α : ℝ} :
    K.tau α ≤ 1 / 128 := by
  have h := div_le_div_of_nonneg_right K.gammaA_le (by norm_num : (0 : ℝ) ≤ 4)
  unfold DimensionalConstants.tau
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (h.trans (by norm_num)))

section Scale

variable {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

private theorem mShifted_eq (n : ℕ) :
    S.mShifted n = Scales.exponent (K.tau α) S.mBase n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ScaleParameters.mShifted, Scales.exponent, ih]

private theorem mShifted_strictMono : StrictMono S.mShifted := by
  intro a b hab
  rw [mShifted_eq, mShifted_eq]
  exact Scales.exponent_strictMono (tau_pos (K := K) S.one_lt_alpha)
      (Nat.zero_lt_of_lt S.one_le_mBase) hab

private theorem base_le_mShifted (n : ℕ) : S.mBase ≤ S.mShifted n := by
  exact (mShifted_strictMono S).monotone (Nat.zero_le n)

private theorem mShifted_step (n : ℕ) :
    (S.mShifted (n + 1) : ℝ) ≤ (1 + K.tau α / 2) * S.mShifted n + 1 := by
  simpa only [mShifted_eq] using
    (Scales.exponent_step_bounds (m₀ := S.mBase) (tau_pos (K := K) S.one_lt_alpha).le n).2.le

theorem stage_radius_pos (n : ℕ) : 0 < S.r n := by
  unfold ScaleParameters.r
  positivity

theorem stage_radius_three_mul_le (n : ℕ) : 3 * S.r n ≤ S.r (n + 1) := by
  unfold ScaleParameters.r
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (mShifted_strictMono S (Nat.lt_succ_self (n + 2)))

theorem stage_radius_strictMono : StrictMono S.r :=
  strictMono_nat_of_lt_succ fun n =>
    (lt_mul_of_one_lt_left (stage_radius_pos S n) (by norm_num)).trans_le
      (stage_radius_three_mul_le S n)

private theorem mShifted_sub_le (j k : ℕ) :
    (S.mShifted (j + k) : ℝ) - S.mShifted j ≤
      k * (K.tau α / 2 * S.mShifted (j + k) + 1) := by
  induction k with
  | zero => simp only [Nat.add_zero, sub_self, Nat.cast_zero, zero_mul, le_refl]
  | succ k ih =>
    have hτ := (tau_pos (K := K) S.one_lt_alpha).le
    have hmono : (S.mShifted (j + k) : ℝ) ≤ S.mShifted (j + k + 1) := by
      exact_mod_cast (mShifted_strictMono S).monotone (Nat.le_succ (j + k))
    have h := mShifted_step S (j + k)
    have hinc := mul_le_mul_of_nonneg_left hmono (show 0 ≤ K.tau α / 2 by positivity)
    have hh := mul_le_mul_of_nonneg_left (add_le_add hinc (le_refl (1 : ℝ))) (Nat.cast_nonneg k)
    rw [Nat.cast_succ, add_mul, ← Nat.add_assoc]
    nlinarith only [ih, h, hh, hinc]

private theorem m_eight (j : ℕ) :
    (1 - 4 * K.tau α) * S.m (j + 8) ≤ (S.m j : ℝ) + 8 := by
  have h := mShifted_sub_le S (j + 2) 8
  norm_num at h
  unfold ScaleParameters.m
  have heq : j + 2 + 8 = j + 8 + 2 := by omega
  rw [heq] at h
  linarith only [h]

private theorem exponent_window_gap (j : ℕ) (hj : 9 ≤ j)
    (hm : 100 ≤ K.tau α * S.mBase) :
    (1 - 2.1 * K.tau α) * S.m j - 2.25 * K.tau α * S.m (j - 1) - S.m (j - 8) ≤
      -(K.tau α / 4) * S.m 0 := by
  let τ := K.tau α
  have ht : 0 < τ := tau_pos S.one_lt_alpha
  have hτ : τ ≤ 1 / 128 := tau_le
  have hstep : (S.m j : ℝ) ≤ (1 + τ / 2) * S.m (j - 1) + 1 := by
    unfold ScaleParameters.m
    have hj' : j - 1 + 2 + 1 = j + 2 := by omega
    simpa only [hj'] using mShifted_step S (j - 1 + 2)
  have h8 := m_eight S (j - 8)
  rw [Nat.sub_add_cancel (show 8 ≤ j by omega)] at h8
  have h0j : (S.m 0 : ℝ) ≤ S.m j := by
    exact_mod_cast (mShifted_strictMono S).monotone (show 0 + 2 ≤ j + 2 by omega)
  have hbase : (S.mBase : ℝ) ≤ S.m j := by
    exact_mod_cast base_le_mShifted S (j + 2)
  have h100 : 100 ≤ τ * S.m j := hm.trans (mul_le_mul_of_nonneg_left hbase ht.le)
  have h2 : 2.24 * (1 + τ / 2) ≤ 2.25 := by linarith only [hτ]
  have hb := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2.24 * τ by positivity)
  have hc := mul_le_mul_of_nonneg_right h2 (show 0 ≤ τ * S.m (j - 1) by positivity)
  have hT := mul_le_mul_of_nonneg_left h0j (show 0 ≤ τ / 4 by positivity)
  change (1 - 2.1 * τ) * S.m j - 2.25 * τ * S.m (j - 1) - S.m (j - 8) ≤
    -(τ / 4) * S.m 0
  change (1 - 4 * τ) * S.m j ≤ (S.m (j - 8) : ℝ) + 8 at h8
  nlinarith only [h8, h100, hb, hc, hT, hτ]

private theorem stage_window_le (j : ℕ) (hj : 9 ≤ j) (hm : 100 ≤ K.tau α * S.mBase) :
    S.r (j - 1) ^ (-(2.25 * K.tau α)) * S.r j ≤
      gammaStar S * (S.r j ^ (2.1 * K.tau α) * S.r (j - 8)) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  unfold gammaStar ScaleParameters.r
  simp only [← Real.rpow_natCast, ← Real.rpow_mul h3.le, ← Real.rpow_add h3]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := exponent_window_gap S j hj hm
  linarith only [h]

theorem label_radius_le_gammaStar_mul {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (hm : 100 ≤ K.tau α * S.mBase)
    {a b : Label d} (ha : a ∈ H) (hb : b ∈ H) (hab : a.generation < b.generation) :
    a.radius ≤ gammaStar S * b.radius := by
  let j := a.generation
  let k := b.generation
  have hj : 9 ≤ j := (hH.1.1 a ha).2.1
  have hτ := tau_pos (K := K) S.one_lt_alpha
  have hpow := Real.rpow_le_rpow (stage_radius_pos S j).le
    ((stage_radius_strictMono S).monotone (show j ≤ k - 1 by omega))
    (show 0 ≤ 2.1 * K.tau α by positivity)
  have hsm := (stage_radius_strictMono S).monotone (show j - 8 ≤ k - 9 by omega)
  have hC : 1 ≤ cRad d := by
    unfold cRad
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  have hγ : 0 ≤ gammaStar S := Real.rpow_nonneg (stage_radius_pos S 0).le _
  calc
    a.radius ≤ cRad d * a.radius := le_mul_of_one_le_left (hH.1.1 a ha).1.le hC
    _ ≤ _ := (hH.2.2.1 a ha).2
    _ ≤ _ := stage_window_le S j hj hm
    _ ≤ gammaStar S * (S.r (k - 1) ^ (2.1 * K.tau α) * S.r (k - 9)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hpow hsm (stage_radius_pos S _).le (Real.rpow_nonneg (stage_radius_pos S _).le _))
        hγ
    _ ≤ gammaStar S * b.radius := mul_le_mul_of_nonneg_left (hH.2.2.1 b hb).1 hγ

theorem gammaStar_pos : 0 < gammaStar S :=
  Real.rpow_pos_of_pos (stage_radius_pos S 0) _

theorem label_radius_le_stage_mul {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) {β : Label d} (hβ : β ∈ H) :
    cRad d * β.radius ≤ gammaStar S * S.r β.generation := by
  have hr := (stage_radius_strictMono S).monotone (Nat.zero_le (β.generation - 1))
  have hτ := tau_pos (K := K) S.one_lt_alpha
  have hr0 : 1 ≤ S.r 0 := by
    unfold ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  have hpow : S.r (β.generation - 1) ^ (-(2.25 * K.tau α)) ≤ gammaStar S :=
    (Real.rpow_le_rpow_of_nonpos (stage_radius_pos S 0) hr
      (by linarith only [hτ])).trans
      (Real.rpow_le_rpow_of_exponent_le hr0 (by linarith only [hτ]))
  exact (hH.2.2.1 β hβ).2.trans (mul_le_mul_of_nonneg_right hpow (stage_radius_pos S _).le)

end Scale

theorem forHierarchyScales_of_thresholds
    {Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (R ε : ℝ) (hε : 0 < ε)
    (h : ∀ K α (S : ScaleParameters K α), 1 < α → α ≤ d / 2 →
      R ≤ K.rSep → 100 ≤ K.tau α * S.mBase → gammaStar S ≤ ε → Ψ K α S) :
    ForHierarchyScales d Ψ := by
  unfold ForHierarchyScales EventuallyDim EventuallyScales
  apply Eventually.of_forall
  intro γA
  apply Eventually.of_forall
  intro cEff
  filter_upwards [eventually_ge_atTop R] with rSep hrSep
  apply Eventually.of_forall
  intro cShell
  apply Eventually.of_forall
  intro cB
  apply Eventually.of_forall
  intro cCap
  apply Eventually.of_forall
  intro cDep
  apply Eventually.of_forall
  intro c0 K _ _ hsep _ _ E _ _ _ α hα hαd
  have hτ := tau_pos (K := K) hα
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (100 / K.tau α)
  have hlarge (m : ℕ) (hm : m₀ ≤ m) : 100 ≤ K.tau α * m := by
    rw [mul_comm]
    exact (div_le_iff₀ hτ).mp (hm₀.trans (by exact_mod_cast hm))
  have hpow : Tendsto (fun m : ℕ => (3 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hdecay : Tendsto (fun m : ℕ => ((3 : ℝ) ^ m) ^ (-(K.tau α / 4))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (div_pos hτ (by norm_num))).comp hpow
  filter_upwards [eventually_ge_atTop m₀, hdecay.eventually (eventually_lt_nhds hε)] with m hm hgm
  apply Eventually.of_forall
  intro η S hSm
  have hbase : (3 : ℝ) ^ m ≤ S.r 0 := by
    unfold ScaleParameters.r ScaleParameters.m
    rw [← hSm]
    exact pow_le_pow_right₀ (by norm_num) (base_le_mShifted S 2)
  apply h K α S hα hαd (hsep ▸ hrSep) (hSm ▸ hlarge m hm)
  rw [gammaStar, neg_div]
  exact (Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith only [hτ])).trans hgm.le

end IsotropicDrift.Construction
