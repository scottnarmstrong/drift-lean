/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.BaseRows
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Entrance

/-!
# Scale inequalities for the mean density

The update factor in Section 15 and the base bounds used in Section 15.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem shifted_eq {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (j : ℕ) : S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ScaleParameters.mShifted, Scales.exponent, ih]

/-- `L_n ≥ r_n^{τ/2}` (Lemma `l.entrance`(a)). -/
theorem bigL_ge_r_rpow {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (hm : 40 ≤ S.mBase) (n : ℕ) : S.r n ^ (K.tau α / 2) ≤ S.bigL n := by
  have ht : 0 < K.tau α := K.tau_pos S.one_lt_alpha
  have H := ((Scales.entrance_a ht K.tau_bounds.1 hm).1 (n + 2)).1
  have hle := (Scales.exponent_strictMono ht S.one_le_mBase).monotone (Nat.le_succ (n + 2))
  rw [Scales.radius, Scales.scaleRatio, pow_sub₀ (3 : ℝ) (by norm_num) hle] at H
  simpa only [ScaleParameters.r, ScaleParameters.m, shifted_eq, ScaleParameters.bigL,
    div_eq_mul_inv] using H

/-- The base scale is at most every `r_n`. -/
theorem base_le_r {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (n : ℕ) :
    (3 : ℝ) ^ S.mBase ≤ S.r n := by
  have ht : 0 < K.tau α := K.tau_pos S.one_lt_alpha
  apply pow_le_pow_right₀ (by norm_num)
  rw [ScaleParameters.m, shifted_eq]
  exact (Nat.le_add_right _ _).trans (Scales.base_add_le_exponent ht S.one_le_mBase _)

private theorem update_factor_le {K : DimensionalConstants d} {E : ExtraConstants d} {α : ℝ}
    (S : ScaleParameters K α) (hd : 3 ≤ d) (hm : 40 ≤ S.mBase)
    (η Lam : ℝ) (n : ℕ) (hDepth : E.cDepth ^ (n + 1) ≤ S.r n ^ (K.delta1 α / 10)) :
    E.cDepth ^ (n + 1) * Mg ⟨K, E, α, S, η, Lam⟩ n ≤
      (10 : ℝ) ^ (-4 : ℤ) * S.r n ^ (11 * K.delta1 α / 10 - 3 * K.tau α / 2) := by
  let r := S.r n
  let L := S.bigL n
  let τ := K.tau α
  let δ := K.delta1 α
  let ν := (nSub d : ℝ)
  have ht : 0 < τ := K.tau_pos S.one_lt_alpha
  have hr : 0 < r := by dsimp [r, ScaleParameters.r]; positivity
  have hr₁ : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hL : r ^ (τ / 2) ≤ L := bigL_ge_r_rpow S hm n
  have hL₁ : 1 ≤ L := (Real.one_le_rpow hr₁ (by positivity)).trans hL
  have hν : (4 : ℝ) ≤ ν := by
    dsimp [ν, nSub]
    exact_mod_cast (show 4 ≤ 10 * d by omega)
  have hexp : 1 / ν - 5 / 4 ≤ -1 := by
    have h := (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hν)
    linarith only [h]
  have hpow : L ^ (1 / ν - 5 / 4) ≤ r ^ (-(τ / 2)) := calc
    _ ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL₁ hexp
    _ ≤ (r ^ (τ / 2)) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr _) hL (by norm_num)
    _ = _ := by rw [← Real.rpow_mul hr.le]; congr 1; ring
  change E.cDepth ^ (n + 1) *
      (r ^ δ * (L ^ (1 / ν) * (r ^ (-τ) / 10 ^ 4) * L ^ (-(5 / 4 : ℝ)))) ≤ _
  calc
    _ = E.cDepth ^ (n + 1) *
        (r ^ δ * (r ^ (-τ) / 10 ^ 4) * L ^ (1 / ν - 5 / 4)) := by
      rw [sub_eq_add_neg, Real.rpow_add (zero_lt_one.trans_le hL₁)]
      ring
    _ ≤ r ^ (δ / 10) * (r ^ δ * (r ^ (-τ) / 10 ^ 4) * r ^ (-(τ / 2))) :=
      mul_le_mul hDepth (mul_le_mul_of_nonneg_left hpow (by positivity))
        (by positivity) (Real.rpow_nonneg hr.le _)
    _ = _ := by
      calc
        _ = (10 : ℝ) ^ (-4 : ℤ) * (r ^ (δ / 10) * r ^ δ * r ^ (-τ) * r ^ (-(τ / 2))) := by
          norm_num
          ring
        _ = _ := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
          congr 2
          ring

/-- All base-size bounds needed for the mean density hold beyond one base exponent. -/
theorem eventually_density_scales (K : DimensionalConstants d) (E : ExtraConstants d)
    {α : ℝ} (hd : 3 ≤ d) (hα : 1 < α) :
    ∀ᶠ m in Filter.atTop, ∀ S : ScaleParameters K α, S.mBase = m →
      40 ≤ S.mBase ∧ 2 ≤ ((3 : ℝ) ^ S.mBase) ^ (K.tau α ^ 2 / 4) ∧
        60 ≤ ((3 : ℝ) ^ S.mBase) ^ (K.tau α / 2) ∧
        ∀ n, 60 ≤ S.r n ^ (K.tau α / 2) ∧
          ∀ η Lam : ℝ, E.cDepth ^ (n + 1) * Mg ⟨K, E, α, S, η, Lam⟩ n ≤
            (10 : ℝ) ^ (-4 : ℤ) * S.r n ^ (11 * K.delta1 α / 10 - 3 * K.tau α / 2) := by
  have ht := K.tau_pos hα
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hδ : 0 < K.delta1 α / 10 := by
    rw [K.delta1_eq]
    exact div_pos (div_pos ht (mul_pos (by norm_num) hdpos)) (by norm_num)
  obtain ⟨M₂, h₂⟩ := ScaleParameters.eventually_eps_quarter K hα
  obtain ⟨M₆₀, h₆₀⟩ := ScaleParameters.eventually_sixty_le_bigL K hα
  obtain ⟨MΛ, hΛ⟩ := ScaleParameters.eventually_stage_pow_le_r_rpow K hα E.cDepth hδ
  filter_upwards [Filter.eventually_ge_atTop (40 : ℕ), Filter.eventually_ge_atTop M₂,
    Filter.eventually_ge_atTop M₆₀, Filter.eventually_ge_atTop MΛ] with m hm hm₂ hm₆₀ hmΛ S hS
  subst m
  have hbase := (h₆₀ S hm₆₀ 0).1
  refine ⟨hm, (h₂ S hm₂ 0).1, hbase, fun n => ⟨?_, ?_⟩⟩
  · apply hbase.trans
    apply Real.rpow_le_rpow (by positivity) _ (half_pos ht).le
    apply pow_le_pow_right₀ (by norm_num)
    rw [ScaleParameters.m, shifted_eq]
    exact (Nat.le_add_right _ _).trans (Scales.base_add_le_exponent ht S.one_le_mBase _)
  · intro η Lam
    exact update_factor_le S hd hm η Lam n (hΛ S hmΛ n)

end IsotropicDrift.Construction

end
