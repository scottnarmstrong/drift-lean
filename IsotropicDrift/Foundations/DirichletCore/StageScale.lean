/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.ScaleParametersStage
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
import IsotropicDrift.Foundations.MainDeduction.Stage
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Basic
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Stage and comparison radii in the Dirichlet argument

The paper, Section 15.
-/

public section

open Filter IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem exponent_step_upper (S : ScaleParameters K α) (n : ℕ) :
    (S.m (n + 1) : ℝ) < (1 + K.tau α / 2) * S.m n + 1 := by
  simpa only [ScaleParameters.m, mShifted_eq_exponent, Nat.add_right_comm n 1 2] using
    (Scales.exponent_step_bounds (m₀ := S.mBase) (K.tau_pos S.one_lt_alpha).le (n + 2)).2

private theorem base_le_stage_exponent (S : ScaleParameters K α) (n : ℕ) : S.mBase ≤ S.m n := by
  rw [ScaleParameters.m, mShifted_eq_exponent]
  exact (Nat.le_add_right _ _).trans
    (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase (n + 2))

/-- The comparison stage is at least nine and at a large base its exponent
obeys the two one-step inequalities used in Section 15. The threshold
for the comparison radius depends on the scale parameters. -/
theorem exists_dirichlet_stage_exponents (hα : 1 < α) :
    ∃ b₀ : ℕ, ∀ S : ScaleParameters K α, b₀ ≤ S.mBase →
    ∃ R₀ : ℝ, ∀ m : ℕ, R₀ ≤ (3 : ℝ) ^ m →
      let N := S.stage m
      9 ≤ N ∧ (S.m N : ℝ) ≤ (1 - K.tau α / 4) * m ∧
        (m : ℝ) ≤ (1 + K.tau α) * S.m N ∧
        (S.m N : ℝ) ≤ (1 + K.tau α) * S.m (N - 1) := by
  let τ := K.tau α
  have ht := K.tau_pos hα
  have ht' := K.tau_bounds (α := α) |>.1
  let a := τ * (1 - τ) / 4
  have ha : 0 < a := mul_pos ht (by linarith only [ht']) |> fun h => div_pos h (by norm_num)
  have hc : 0 < 1 - τ / 4 := by linarith only [ht']
  obtain ⟨b₀, hb₀⟩ := exists_nat_gt a⁻¹
  refine ⟨b₀, fun S hbase => ?_⟩
  have hlarge (i : ℕ) : 1 ≤ a * S.m i := by
    have h := hb₀.le.trans (show (b₀ : ℝ) ≤ S.m i by
      exact_mod_cast hbase.trans (base_le_stage_exponent S i))
    have hh := mul_le_mul_of_nonneg_left h ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at hh
  obtain ⟨Rstage, hStage⟩ := MainDeduction.stage_bounds S
  obtain ⟨M, hM⟩ := exists_nat_gt ((S.m 9 : ℝ) / (1 - τ / 4))
  refine ⟨max Rstage ((3 : ℝ) ^ M), fun m hm => ?_⟩
  obtain ⟨hhi, hmax, _, _⟩ := hStage m ((le_max_left _ _).trans hm)
  have hMm := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp ((le_max_right _ _).trans hm)
  have h9 := hmax 9 (((div_lt_iff₀ hc).mp hM).le.trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hMm) hc.le).trans_eq (mul_comm _ _)))
  let N := S.stage m
  have hn : (1 - τ / 4) * m < S.m (N + 1) :=
    lt_of_not_ge fun h => Nat.not_succ_le_self _ (hmax _ h)
  have hb : (S.m (N + 1) : ℝ) ≤ (1 - τ / 4) * ((1 + τ) * S.m N) := by
    calc
      _ ≤ (1 + τ / 2) * S.m N + 1 := (exponent_step_upper S N).le
      _ ≤ (1 + τ / 2) * S.m N + a * S.m N := add_le_add_right (hlarge N) _
      _ = _ := by dsimp only [a]; ring
  refine ⟨h9, hhi, le_of_mul_le_mul_left (hn.le.trans hb) hc, ?_⟩
  have hpre : N - 1 + 1 = N := by dsimp only [N]; omega
  calc
    (S.m N : ℝ) ≤ (1 + τ / 2) * S.m (N - 1) + 1 := by
      have h := (exponent_step_upper S (N - 1)).le
      rwa [hpre] at h
    _ ≤ (1 + τ / 2) * S.m (N - 1) + a * S.m (N - 1) := add_le_add_right (hlarge _) _
    _ ≤ (1 + τ) * S.m (N - 1) := by
      have ha' : a ≤ τ / 2 := by dsimp only [a]; nlinarith only [sq_nonneg τ, ht]
      have h := mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) (S.m (N - 1)))
      linarith only [h]

/-- At sufficiently large triadic radii, the comparison length l and the
exceptional radius in Section 15 satisfy the geometric relations of Section 15. -/
theorem exists_dirichlet_cover_scales (hd : 3 ≤ d) (hα : 1 < α) (S : ScaleParameters K α) :
    ∃ R₀ : ℝ, ∀ m : ℕ, R₀ ≤ (3 : ℝ) ^ m →
      let R : ℝ := 3 ^ m
      let l := S.r (S.stage m)
      let ρ := 4 * Real.sqrt d * (3 : ℝ) ^ ((1 - K.tau α / 8) * m)
      100 * l ≤ ρ ∧ ρ ≤ R ∧ 8 * l ≤ R ∧ Real.sqrt d * l < ρ := by
  let τ := K.tau α
  have ht := K.tau_pos hα
  have hτ : 0 < τ / 8 := by positivity
  obtain ⟨Ra, hStage⟩ := MainDeduction.stage_bounds S
  have hlim : Tendsto (fun m : ℕ => (3 : ℝ) ^ (τ / 8 * (m : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hτ)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hlim.eventually_ge_atTop (max 100 (4 * Real.sqrt d)))
  refine ⟨max Ra ((3 : ℝ) ^ M), fun m hm => ?_⟩
  let T := (3 : ℝ) ^ (τ / 8 * (m : ℝ))
  have hmM := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp ((le_max_right _ _).trans hm)
  have hT : max 100 (4 * Real.sqrt d) ≤ T := hM m hmM
  have hTd : 4 * Real.sqrt d ≤ T := (le_max_right _ _).trans hT
  have hT100 : 100 ≤ T := (le_max_left _ _).trans hT
  let L := (3 : ℝ) ^ ((1 - τ / 4) * (m : ℝ))
  have hl : S.r (S.stage m) ≤ L := (hStage m ((le_max_left _ _).trans hm)).2.2.2
  have hρ' : (3 : ℝ) ^ ((1 - τ / 8) * (m : ℝ)) = L * T := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  have hR' : (3 : ℝ) ^ m = (L * T) * T := by
    rw [← Real.rpow_natCast, ← hρ', ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  have hL : 0 < L := Real.rpow_pos_of_pos (by norm_num) _
  have hTd₀ : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  have hTd₁ : 1 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by simpa using show (1 : ℝ) ≤ d by exact_mod_cast (show 1 ≤ d by omega))
  have hT₁ : 1 ≤ T := (by norm_num : (1 : ℝ) ≤ 100).trans hT100
  dsimp only
  rw [hρ', hR']
  constructor
  · have hb : 100 ≤ 4 * Real.sqrt d * T := by
      have hh := mul_le_mul_of_nonneg_right hTd₁ (show 0 ≤ T from (zero_le_one.trans hT₁))
      linarith only [hh, hT100, hT₁]
    exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right hb hL.le).trans_eq (by ring))
  constructor
  · exact mul_le_mul_of_nonneg_right hTd (mul_nonneg hL.le (zero_le_one.trans hT₁))
      |>.trans_eq (by ring)
  constructor
  · have hLT : L ≤ L * T := le_mul_of_one_le_right hL.le hT₁
    exact (mul_le_mul_of_nonneg_left (hl.trans hLT) (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right ((by norm_num : (8 : ℝ) ≤ 100).trans hT100)
        (mul_nonneg hL.le (zero_le_one.trans hT₁))).trans_eq (by ring))
  · have hLT : L ≤ L * T := le_mul_of_one_le_right hL.le hT₁
    refine (mul_le_mul_of_nonneg_left (hl.trans hLT) hTd₀.le).trans_lt ?_
    have hp := mul_pos hTd₀ (mul_pos hL (zero_lt_one.trans_le hT₁))
    linarith only [hp]

end IsotropicDrift.Foundations.DirichletCore
