/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RecordsBuild.Lift
import IsotropicDrift.Proofs.RecordsBuild.ScaleSteps
public import IsotropicDrift.Proofs.RecordsBuild.RebuildBalls
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Window
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scales of the rebuilding (Section 13)

The radii `ϱ_k = 1.2 r_{k-1}^{-2.25τ} r_k` at least double with `k`, so that
`2 c_d ∑_{9 ≤ k ≤ n} ϱ_k ≤ 4 c_d ϱ_n`.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- `ϱ_{j+2} ≥ 2 ϱ_{j+1}` once `τ m_{j+1} ≥ 5`. -/
theorem rhoGen_double (S : ScaleParameters K α) (j : ℕ) (h5 : 5 ≤ K.tau α * S.m (j + 1)) :
    2 * rhoGen S (j + 1) ≤ rhoGen S (j + 2) := by
  have ht := K.tau_pos S.one_lt_alpha
  have htm := hierarchy_tau_le (K := K) (α := α)
  have F1 := recordsBuild_scale_m_step S (j + 1)
  have F2 := recordsBuild_scale_m_step_lt S j
  have F3 : (S.m j : ℝ) ≤ S.m (j + 1) := by exact_mod_cast recordsBuild_scale_m_mono S (Nat.le_succ j)
  have hexp : ((S.m j : ℝ) * (-(2.25 * K.tau α)) + S.m (j + 1)) + 1 ≤
      (S.m (j + 1) : ℝ) * (-(2.25 * K.tau α)) + S.m (j + 2) := by
    set τ := K.tau α
    have h1 : (S.m (j + 1 + 1) : ℝ) = S.m (j + 2) := rfl
    rw [h1] at F1
    nlinarith only [F1, F2, F3, ht, htm, h5]
  have e1 : rhoGen S (j + 1) = 1.2 * (3 : ℝ) ^ ((S.m j : ℝ) * (-(2.25 * K.tau α)) + S.m (j + 1)) := by
    unfold rhoGen
    rw [Nat.add_sub_cancel, recordsBuild_scale_r_rpow S j, recordsBuild_scale_r_eq S (j + 1), ← Real.rpow_add (by norm_num)]
  have e2 : rhoGen S (j + 2) =
      1.2 * (3 : ℝ) ^ ((S.m (j + 1) : ℝ) * (-(2.25 * K.tau α)) + S.m (j + 2)) := by
    unfold rhoGen
    rw [show j + 2 - 1 = j + 1 from rfl, recordsBuild_scale_r_rpow S (j + 1), recordsBuild_scale_r_eq S (j + 2),
      ← Real.rpow_add (by norm_num)]
  rw [e1, e2]
  have h3 : (2 : ℝ) * (3 : ℝ) ^ ((S.m j : ℝ) * (-(2.25 * K.tau α)) + S.m (j + 1)) ≤
      (3 : ℝ) ^ (((S.m j : ℝ) * (-(2.25 * K.tau α)) + S.m (j + 1)) + 1) := by
    rw [Real.rpow_add_one (by norm_num)]
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
      ((S.m j : ℝ) * (-(2.25 * K.tau α)) + S.m (j + 1))
    nlinarith only [this]
  have h4 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num) hexp
  nlinarith only [h3, h4]

/-- The sum of the radii `ϱ_k`, `9 ≤ k ≤ n`, is at most `2 ϱ_n`. -/
theorem rhoGen_sum_le (S : ScaleParameters K α)
    (h2 : ∀ k, 10 ≤ k → 2 * rhoGen S (k - 1) ≤ rhoGen S k) (n : ℕ) :
    ∑ k ∈ Finset.Icc 9 n, rhoGen S k ≤ 2 * rhoGen S n := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega)]
    simpa using (rhoGen_pos S 0).le
  | succ n ih =>
    by_cases hn : 9 ≤ n
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have := h2 (n + 1) (by omega)
      rw [Nat.add_sub_cancel] at this
      linarith only [ih, this]
    · by_cases hn9 : n + 1 = 9
      · rw [hn9, Finset.Icc_self, Finset.sum_singleton]
        linarith only [rhoGen_pos S 9]
      · rw [Finset.Icc_eq_empty (by omega)]
        simp
        exact (rhoGen_pos S _).le

/-- `2 c_d ∑_{9 ≤ k ≤ n} ϱ_k ≤ 4 c_d ϱ_n`. -/
theorem rebuildRadius_nine_le (S : ScaleParameters K α)
    (h2 : ∀ k, 10 ≤ k → 2 * rhoGen S (k - 1) ≤ rhoGen S k) (n : ℕ) :
    rebuildRadius S n 9 ≤ 4 * (2 * 12 ^ d + 3) * rhoGen S n := by
  unfold rebuildRadius
  have := rhoGen_sum_le S h2 n
  have hc : (0 : ℝ) ≤ 2 * (2 * 12 ^ d + 3) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left this hc]

/-- The scale facts of the rebuilding at large base exponents. -/
theorem rebuild_scales :
    ForParameters fun p : ConstructionParams d =>
      (∀ n : ℕ, rebuildRadius p.S n 9 ≤
        1.6 * (2 * 12 ^ d + 3) *
          (3 * (p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n))) ∧
      ∀ n : ℕ, 60 ≤ p.S.r n ^ (0.25 * p.K.tau p.α) := by
  apply forParameters_of_baseThreshold
  intro K E α hα hαd
  have ht := K.tau_pos hα
  obtain ⟨M, HM⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 60
    (show 0 < 0.25 * K.tau α by positivity)
  refine ⟨max ⌈5 / K.tau α⌉₊ M, fun S hS η Lam _ _ => ⟨fun n => ?_, HM S ((le_max_right _ _).trans hS)⟩⟩
  have h5 : (5 : ℝ) ≤ K.tau α * S.mBase := by
    have h1 : ⌈5 / K.tau α⌉₊ ≤ S.mBase := (le_max_left _ _).trans hS
    have h2 : 5 / K.tau α ≤ S.mBase := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rwa [div_le_iff₀ ht, mul_comm] at h2
  have hdouble : ∀ k, 10 ≤ k → 2 * rhoGen S (k - 1) ≤ rhoGen S k := by
    intro k hk
    have h5' : 5 ≤ K.tau α * (S.m (k - 2 + 1) : ℝ) := by
      have : (S.mBase : ℝ) ≤ S.m (k - 2 + 1) := by exact_mod_cast recordsBuild_scale_base_le_m S _
      nlinarith only [h5, this, ht]
    have := rhoGen_double S (k - 2) h5'
    rwa [show k - 2 + 1 = k - 1 by omega, show k - 2 + 2 = k by omega] at this
  have := rebuildRadius_nine_le S hdouble n
  unfold rhoGen at this
  nlinarith only [this]

/-- Copied from the private `old_radius_le_scaled_floor` of `RepairConseq/OldRadii` (Section 13). -/
theorem old_radius_scaled_floor {K : DimensionalConstants d} {a : ℝ}
    (S : ScaleParameters K a) (hm : 40 ≤ S.mBase) {n : ℕ} (hn : 8 ≤ n)
    (hC : ∀ j, (3 : ℝ) ^ (10 : ℝ) ≤ S.r j ^ (0.05 * K.tau a)) :
    S.r (n - 1) ^ (-(2.25 * K.tau a)) * S.r n ≤
      S.r n ^ (-(0.25 * K.tau a)) * (S.r n ^ (2.1 * K.tau a) * S.r (n + 1 - 9)) := by
  let τ := K.tau a
  let r := S.r n
  let R := S.r (n - 1)
  have ht := K.tau_pos S.one_lt_alpha
  have ht' := K.tau_bounds (α := a) |>.1
  have hr := hierarchy_radius_pos S n
  have hR := hierarchy_radius_pos S (n - 1)
  have hR₁ := hierarchy_radius_one_le S (n - 1)
  have hn' : n - 1 + 1 = n := by omega
  have h3 : (3 : ℝ) ≤ R ^ (0.05 * τ) := (by norm_num : (3 : ℝ) ≤ 3 ^ (10 : ℝ)).trans (hC _)
  have hback : r ≤ R ^ (1.02 : ℝ) := by
    change S.r n ≤ _
    rw [← hn', repair_radius_next]
    calc
      _ ≤ (3 * R ^ (τ / 2)) * R :=
        mul_le_mul_of_nonneg_right (repair_entrance_ratio S hm (n - 1)).2 hR.le
      _ ≤ (R ^ (0.05 * τ) * R ^ (τ / 2)) * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hR.le _)) hR.le
      _ ≤ _ := by
        rw [← Real.rpow_add hR, ← Real.rpow_add_one hR.ne']
        exact Real.rpow_le_rpow_of_exponent_le hR₁ (by dsimp only [τ]; linarith only [ht'])
  have hprev : R ^ (-(2.25 * τ)) ≤ r ^ (-(2.20 * τ)) := by
    calc
      _ ≤ R ^ ((1.02 : ℝ) * -(2.20 * τ)) :=
        Real.rpow_le_rpow_of_exponent_le hR₁ (by dsimp only [τ]; linarith only [ht])
      _ ≤ _ := by
        rw [Real.rpow_mul hR.le]
        exact Real.rpow_le_rpow_of_nonpos hr hback (by dsimp only [τ]; linarith only [ht])
  have hfloor : r ^ (1 - 1.95 * τ) ≤ r ^ (2.1 * τ) * S.r (n + 1 - 9) := by
    have hc : 1 ≤ (3 : ℝ) ^ (-10 : ℝ) * r ^ (0.05 * τ) := by
      calc
        1 = (3 : ℝ) ^ (-10 : ℝ) * 3 ^ (10 : ℝ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (hC n) (by positivity)
    calc
      _ ≤ ((3 : ℝ) ^ (-10 : ℝ) * r ^ (0.05 * τ)) * r ^ (1 - 1.95 * τ) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hr.le _) hc
      _ = r ^ (2.1 * τ) * ((3 : ℝ) ^ (-10 : ℝ) * r ^ (1 - 4 * τ)) := by
        have he : r ^ (0.05 * τ) * r ^ (1 - 1.95 * τ) =
            r ^ (2.1 * τ) * r ^ (1 - 4 * τ) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
        calc
          _ = 3 ^ (-10 : ℝ) * (r ^ (0.05 * τ) * r ^ (1 - 1.95 * τ)) := mul_assoc _ _ _
          _ = _ := by rw [he]; ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (repair_entrance_eight S hm n hn).1 (Real.rpow_nonneg hr.le _)
  change R ^ (-(2.25 * τ)) * r ≤ r ^ (-(0.25 * τ)) * _
  calc
    _ ≤ r ^ (-(2.20 * τ)) * r := mul_le_mul_of_nonneg_right hprev hr.le
    _ = r ^ (-(0.25 * τ)) * r ^ (1 - 1.95 * τ) := by
      rw [← Real.rpow_add_one hr.ne', ← Real.rpow_add hr]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfloor (Real.rpow_nonneg hr.le _)

/-- `r_{n-1}^{-2.25τ} r_n ≤ r_n^{-.25τ} (r_n^{2.1τ} r_{n+1-9})` at large base exponents. -/
theorem floor_scales :
    ForParameters fun p : ConstructionParams d => ∀ n : ℕ, 8 ≤ n →
      p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n ≤
        p.S.r n ^ (-(0.25 * p.K.tau p.α)) * (p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9)) := by
  apply forParameters_of_baseThreshold
  intro K E α hα hαd
  have ht := K.tau_pos hα
  obtain ⟨M, HM⟩ := ScaleParameters.eventually_const_le_r_rpow K hα ((3 : ℝ) ^ (10 : ℝ))
    (show 0 < 0.05 * K.tau α by positivity)
  refine ⟨max 40 M, fun S hS η Lam _ _ n hn => ?_⟩
  exact old_radius_scaled_floor S ((le_max_left _ _).trans hS) hn
    (HM S ((le_max_right _ _).trans hS))

end IsotropicDrift.Construction

end
