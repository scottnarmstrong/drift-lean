/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.ScaleFormulas
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform thresholds for the unit-trace proof

The large base exponent in d.parameters controls every repair stage.
The entrance scale bound in Section 13, is used at the
new stage for the factor L_t in (T2).
-/

public section

open Filter

namespace IsotropicDrift.Foundations.UnitCore

open Construction

/-- A sufficiently large base scale gives all stagewise thresholds, including
the small factors in (T3), (d), and the tolerances in (T2). -/
theorem eventually_repair_scales {d : ℕ} (K : DimensionalConstants d) {α δ : ℝ}
    (hα : 1 < α) (hδ : 0 < δ) {P : ℝ → Prop} (hP : ∀ᶠ r in atTop, P r) :
    ∀ᶠ m : ℕ in atTop, ∀ S : ScaleParameters K α, S.mBase = m →
      ∀ n : ℕ, let r := S.r n; let T := S.r (n + 1); let τ := K.tau α
        P r ∧ 1 ≤ r ∧ r ≤ T ∧ T ^ (τ / 2) ≤ S.bigL (n + 1) ∧
        S.eps (n + 1) ≤ δ ∧ 4 < r ^ (0.20 * τ) ∧
        r ^ (-(0.25 * τ)) ≤ 0.000001 ∧ gammaStar S ≤ 0.00032 := by
  have hτ := hierarchy_tau_pos (K := K) hα
  have hτ₁ : 0 < 0.20 * K.tau α := by positivity
  have hτ₂ : 0 < 0.25 * K.tau α := by positivity
  have hτ₃ : 0 < K.tau α / 4 := by positivity
  have hlarge := (tendsto_rpow_atTop hτ₁).eventually (eventually_gt_atTop (4 : ℝ))
  have hsmall := (tendsto_rpow_neg_atTop hτ₂).eventually
    (eventually_le_nhds (show (0 : ℝ) < 0.000001 by norm_num))
  have hgamma := (tendsto_rpow_neg_atTop hτ₃).eventually
    (eventually_le_nhds (show (0 : ℝ) < 0.00032 by norm_num))
  have heps := (tendsto_rpow_neg_atTop hτ).eventually
    (eventually_le_nhds (show 0 < 10 ^ 4 * δ by positivity))
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hP.and (hlarge.and (hsmall.and (hgamma.and heps))))
  have hexp : Tendsto (fun m : ℕ => (3 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hexp.eventually (eventually_ge_atTop a), eventually_ge_atTop (40 : ℕ)] with m ham hm
  intro S hS n r T τ
  have hmS : 40 ≤ S.mBase := hS ▸ hm
  have he (j : ℕ) : S.mBase ≤ S.m j := by
    rw [ScaleParameters.m, mShifted_eq_exponent]
    exact (Nat.le_add_right _ _).trans (Scales.base_add_le_exponent hτ S.one_le_mBase _)
  have haS (j : ℕ) : a ≤ S.r j := ham.trans (by
    rw [← hS, ScaleParameters.r]
    exact pow_le_pow_right₀ (by norm_num) (he j))
  have hn := ha (S.r n) (haS n)
  have hr : 1 ≤ r := by unfold r ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have hmono : Monotone S.m := by
    intro i j hij
    simp only [ScaleParameters.m, mShifted_eq_exponent]
    exact (Scales.exponent_strictMono hτ S.one_le_mBase).monotone (Nat.add_le_add_right hij 2)
  have hrT : r ≤ T := pow_le_pow_right₀ (by norm_num) (hmono (Nat.le_succ n))
  have hradius (j : ℕ) : S.r j = Scales.radius τ S.mBase (j + 2) := by
    rw [ScaleParameters.r, ScaleParameters.m, Scales.radius, mShifted_eq_exponent]
  have hratio (j : ℕ) : S.bigL j = Scales.scaleRatio τ S.mBase (j + 2) := by
    rw [ScaleParameters.bigL, hradius, hradius, Scales.radius, Scales.radius, Scales.scaleRatio,
      show j + 2 + 1 = j + 1 + 2 by omega]
    rw [div_eq_mul_inv]
    apply (pow_sub₀ (3 : ℝ) (by norm_num) _).symm
    exact (Scales.exponent_strictMono hτ S.one_le_mBase).monotone (by omega)
  have hL : T ^ (τ / 2) ≤ S.bigL (n + 1) := by
    change S.r (n + 1) ^ (τ / 2) ≤ _
    rw [hradius, hratio]
    exact ((Scales.entrance_a hτ K.tau_bounds.1 hmS).1 (n + 1 + 2)).1
  have hε : S.eps (n + 1) ≤ δ := by
    rw [ScaleParameters.eps, div_le_iff₀ (by norm_num), mul_comm]
    exact (ha (S.r (n + 1)) (haS (n + 1))).2.2.2.2
  have hg : gammaStar S ≤ 0.00032 := by
    unfold gammaStar
    rw [neg_div]
    exact (ha (S.r 0) (haS 0)).2.2.2.1
  exact ⟨hn.1, hr, hrT, hL, hε, hn.2.1, hn.2.2.1, hg⟩

end IsotropicDrift.Foundations.UnitCore
