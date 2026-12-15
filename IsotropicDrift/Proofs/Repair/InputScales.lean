/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RepairBasics
import IsotropicDrift.Foundations.Params.Caps
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# Scale bounds for the core merge inputs

The upper bounds in Section 13 use at most four absorption steps after the first core merge.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem scale_exponent_mono (S : ScaleParameters K α) : Monotone S.m := by
  intro i j hij
  simp only [ScaleParameters.m, mShifted_eq_exponent]
  exact (Scales.exponent_strictMono (K.tau_pos S.one_lt_alpha) S.one_le_mBase).monotone
    (Nat.add_le_add_right hij 2)

private theorem cSharp_nonneg (S : ScaleParameters K α) : 0 ≤ K.cSharp α := by
  have ht := K.tau_pos S.one_lt_alpha
  have hsep : 0 ≤ K.rSep := (show 0 ≤ 24 * cRad d by unfold cRad; positivity).trans K.rSep_ge
  have hlog : 0 < Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
    Real.logb_pos (by norm_num) (by linarith only [K.two_le_cShell, hsep])
  unfold DimensionalConstants.cSharp
  positivity

/-- The diameter cap for records is nondecreasing in their date. -/
theorem RepairCtx.aRad_mono (c : RepairCtx d) : Monotone c.aRad := by
  intro i j hij
  have hc : c.p.S.capN (i + 8) ≤ c.p.S.capN (j + 8) := by
    unfold ScaleParameters.capN
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (scale_exponent_mono c.p.S (by omega))) (cSharp_nonneg c.p.S))
  unfold RepairCtx.aRad
  have hr : c.p.S.r i ≤ c.p.S.r j := by
    unfold ScaleParameters.r
    exact pow_le_pow_right₀ (by norm_num) (scale_exponent_mono c.p.S hij)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity))
    hr (by unfold ScaleParameters.r; positivity) (by positivity)

private theorem exponent_step_eq (S : ScaleParameters K α) (j : ℕ) :
    S.m (j + 1) = S.m j + ⌈(K.tau α / 2) * (S.m j : ℝ)⌉₊ := by
  have ht := K.tau_pos S.one_lt_alpha
  have he : (1 + K.tau α / 2) * (S.m j : ℝ) =
      (K.tau α / 2) * (S.m j : ℝ) + S.m j := by ring
  change ⌈(1 + K.tau α / 2) * (S.m j : ℝ)⌉₊ = _
  rw [he, Nat.ceil_add_natCast (by positivity : 0 ≤ (K.tau α / 2) * (S.m j : ℝ)), add_comm]

/-- The allowed expanded radius of an old label is largest at the current stage (Section 13). -/
theorem oldRadius_mono (S : ScaleParameters K α) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    S.r (k - 1) ^ (-(2.25 * K.tau α)) * S.r k ≤
      S.r (n - 1) ^ (-(2.25 * K.tau α)) * S.r n := by
  have ht := K.tau_pos S.one_lt_alpha
  have htm := K.tau_bounds (α := α) |>.1
  have hm : (S.m (k - 1) : ℝ) ≤ S.m (n - 1) :=
    Nat.cast_le.mpr (scale_exponent_mono S (Nat.sub_le_sub_right hkn 1))
  have hc : (⌈(K.tau α / 2) * (S.m (k - 1) : ℝ)⌉₊ : ℝ) ≤
      ⌈(K.tau α / 2) * (S.m (n - 1) : ℝ)⌉₊ :=
    Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_left hm (by positivity)))
  have ht' : 0 ≤ 1 - 2.25 * K.tau α := by linarith only [htm]
  have he (i : ℕ) (hi : 1 ≤ i) :
      -(2.25 * K.tau α) * S.m (i - 1) + S.m i =
        (1 - 2.25 * K.tau α) * S.m (i - 1) +
          (⌈(K.tau α / 2) * (S.m (i - 1) : ℝ)⌉₊ : ℝ) := by
    have h := exponent_step_eq S (i - 1)
    rw [show i - 1 + 1 = i by omega] at h
    rw [h]
    push_cast
    ring
  simp only [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), mul_comm (↑(S.m (_ - 1)) : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by rw [he k hk, he n (hk.trans hkn)]; exact add_le_add (mul_le_mul_of_nonneg_left hm ht') hc)

private theorem four_step_exponent {τ : ℝ} (ht : 0 ≤ τ) (htm : τ ≤ 1 / 128) :
    1 ≤ (1 - 1.98 * τ) * (1 + τ / 2) ^ 4 := by
  have hpos : 0 ≤ 1 - 1.98 * τ := by linarith only [htm]
  have hp : 1 + 2 * τ + 1.5 * τ ^ 2 ≤ (1 + τ / 2) ^ 4 := by
    nlinarith only [pow_nonneg ht 3, pow_nonneg ht 4]
  have hc : 0 ≤ 0.02 - (2.46 + 2.97 / 128) * τ := by linarith only [htm]
  calc
    1 ≤ (1 - 1.98 * τ) * (1 + 2 * τ + 1.5 * τ ^ 2) := by
      nlinarith only [mul_nonneg ht hc, mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr htm)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hpos

private theorem radius_four_back (S : ScaleParameters K α) {n : ℕ} (hn : 4 ≤ n) :
    S.r (n - 4) ≤ S.r n ^ (1 - 1.98 * K.tau α) := by
  have ht := K.tau_pos S.one_lt_alpha
  have htm := K.tau_bounds (α := α) |>.1
  have h := (Scales.exponent_iterate (m₀ := S.mBase) ht.le (n - 4 + 2) 4 (by decide)).1
  rw [show n - 4 + 2 + 4 = n + 2 by omega] at h
  have h' : (1 + K.tau α / 2) ^ 4 * (S.m (n - 4) : ℝ) ≤ S.m n := by
    simpa only [ScaleParameters.m, mShifted_eq_exponent] using h
  simp only [ScaleParameters.r, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    (S.m (n - 4) : ℝ) ≤ ((1 - 1.98 * K.tau α) * (1 + K.tau α / 2) ^ 4) * S.m (n - 4) := by
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (four_step_exponent ht.le htm)
    _ ≤ _ := by
      rw [mul_assoc, mul_comm (↑(S.m n) : ℝ)]
      exact mul_le_mul_of_nonneg_left h' (by linarith only [htm])

private theorem base_le_m (S : ScaleParameters K α) (n : ℕ) : S.mBase ≤ S.m n := by
  rw [ScaleParameters.m, mShifted_eq_exponent]
  exact (Nat.le_add_right _ _).trans
    (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase (n + 2))

private theorem radius_old_scaled (S : ScaleParameters K α) (hm : 40 ≤ S.mBase)
    {n : ℕ} (hn : 1 ≤ n) :
    S.r (n - 1) ^ (-(2.25 * K.tau α)) * S.r n ≤ S.r n ^ (1 - 1.98 * K.tau α) := by
  have ht := K.tau_pos S.one_lt_alpha
  have htm := K.tau_bounds (α := α) |>.1
  have hu := (Scales.exponent_step_bounds (m₀ := S.mBase) ht.le (n - 1 + 2)).2
  rw [show n - 1 + 2 + 1 = n + 2 by omega] at hu
  have hu' : (S.m n : ℝ) < (1 + K.tau α / 2) * S.m (n - 1) + 1 := by
    simpa only [ScaleParameters.m, mShifted_eq_exponent] using hu
  have hm' : (40 : ℝ) ≤ S.m (n - 1) := by exact_mod_cast hm.trans (base_le_m S _)
  have hc : (S.m n : ℝ) ≤ 1.1 * S.m (n - 1) := by
    have hh := mul_le_mul_of_nonneg_right (show 1 + K.tau α / 2 ≤ 1.01 by
      linarith only [htm]) (Nat.cast_nonneg (α := ℝ) (S.m (n - 1)))
    linarith only [hu', hm', hh]
  simp only [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1.98 * K.tau α by positivity)
  have hp := mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) (S.m (n - 1)))
  linarith only [hh, hp]

private theorem cap_cost_le_linear (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (n : ℕ) :
    (S.capN (n + 4) : ℝ) ≤ (1 + 1.33 * K.cSharp α) * S.m n := by
  have hc := (S.capN_lt hm n).2
  rw [ScaleParameters.r, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hc
  have h₁ : (1 : ℝ) ≤ S.m n := by exact_mod_cast S.one_le_mBase.trans (base_le_m S n)
  linarith only [hc, h₁]

/-- Beyond a base-exponent threshold, the initial core radius cap leaves room for five merges
at the rate (r^{.001\tau}) each (Section 13). -/
theorem eventually_core_input_radius (hα : 1 < α) :
    ∃ M : ℕ, ∀ (S : ScaleParameters K α), M ≤ S.mBase → ∀ n : ℕ, 8 ≤ n →
      max (2.3 * (262 * Real.sqrt d * (S.capN (n + 1 - 5 + 8) : ℝ) * S.r (n + 1 - 5)))
        (6 * S.r (n - 1) ^ (-(2.25 * K.tau α)) * S.r n) ≤
        S.r n ^ (1 - 1.975 * K.tau α) := by
  have ht := K.tau_pos hα
  let C := 2.3 * (262 * Real.sqrt d) * (1 + 1.33 * K.cSharp α)
  obtain ⟨A, hA⟩ := ScaleParameters.eventually_const_le_r_rpow K hα C
    (show 0 < 0.0025 * K.tau α by positivity)
  obtain ⟨B, hB⟩ := ScaleParameters.eventually_m_rpow_le_r_rpow K hα 1
    (show 0 < 0.0025 * K.tau α by positivity)
  obtain ⟨D, hD⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 6
    (show 0 < 0.005 * K.tau α by positivity)
  refine ⟨max 40 (max A (max B D)), fun S hm n hn => ?_⟩
  have h40 : 40 ≤ S.mBase := (le_max_left _ _).trans hm
  have hA' := hA S ((le_max_left _ _).trans ((le_max_right _ _).trans hm)) n
  have hB' := hB S ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))) n
  have hD' := hD S ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))) n
  have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
  rw [Real.rpow_one] at hB'
  have hC : C * S.m n ≤ S.r n ^ (0.005 * K.tau α) := by
    have h := mul_le_mul hA' hB' (Nat.cast_nonneg _) (Real.rpow_nonneg hr.le _)
    rwa [← Real.rpow_add hr, ← add_mul, show (0.0025 : ℝ) + 0.0025 = 0.005 by norm_num] at h
  have hcombine : S.r n ^ (0.005 * K.tau α) * S.r n ^ (1 - 1.98 * K.tau α) =
      S.r n ^ (1 - 1.975 * K.tau α) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  apply max_le
  · rw [show n + 1 - 5 = n - 4 by omega, show n - 4 + 8 = n + 4 by omega]
    have hcost := mul_le_mul_of_nonneg_left (cap_cost_le_linear S h40 n)
      (show 0 ≤ 2.3 * (262 * Real.sqrt d) by positivity)
    calc
      _ = (2.3 * (262 * Real.sqrt d) * S.capN (n + 4)) * S.r (n - 4) := by ring
      _ ≤ (C * S.m n) * S.r (n - 4) := by
        apply mul_le_mul_of_nonneg_right _ (by unfold ScaleParameters.r; positivity)
        simpa only [C, mul_assoc] using hcost
      _ ≤ _ := (mul_le_mul hC (radius_four_back S (by omega))
        (by unfold ScaleParameters.r; positivity) (Real.rpow_nonneg hr.le _)).trans_eq hcombine
  · rw [mul_assoc]
    exact (mul_le_mul hD' (radius_old_scaled S h40 (by omega))
      (by unfold ScaleParameters.r; positivity) (Real.rpow_nonneg hr.le _)).trans_eq hcombine

end IsotropicDrift.Construction
