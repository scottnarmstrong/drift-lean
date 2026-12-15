/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.RepairBasics
import IsotropicDrift.Foundations.Params.Caps
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# The repair cap bounds
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A deterministic consequence that holds beyond a base-exponent threshold after choosing the
dimensional constants and the exponent has the construction's parameter prefix. -/
theorem forParameters_of_baseThreshold {Ψ : ConstructionParams d → Prop}
    (h : ∀ (K : DimensionalConstants d) (E : ExtraConstants d) (α : ℝ),
      1 < α → α ≤ d / 2 →
      ∃ M : ℕ, ∀ (S : ScaleParameters K α), M ≤ S.mBase → ∀ η Lam : ℝ,
        1 ≤ Lam → Lam ≤ 1 + η → Ψ ⟨K, E, α, S, η, Lam⟩) : ForParameters Ψ := by
  unfold ForParameters EventuallyDim EventuallyScales
  iterate 8
    apply Eventually.of_forall
    intro
  intro K _ _ _ _ _ E _ _ _ α hα hd
  obtain ⟨M, hM⟩ := h K E α hα hd
  filter_upwards [eventually_ge_atTop M] with m hm
  apply Eventually.of_forall
  intro η S hS Lam hLam hLamη
  exact hM S (hS ▸ hm) η Lam hLam hLamη

private theorem dim_ge_three {α : ℝ} (hα : 1 < α) (hαd : α ≤ d / 2) : 3 ≤ d := by
  by_contra! hd
  have hd' : (d : ℝ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
  linarith only [hα, hαd, hd']

private theorem capW1_uniform_log {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (hd : 3 ≤ d) (hm : 40 ≤ S.mBase) (n : ℕ) :
    ((6 * 3 ^ d * (20 + S.capN (n + 4)) : ℕ) : ℝ) ≤
      (135 * (3 : ℝ) ^ d / Real.log 3) * Real.log (S.r n) := by
  have hr : 0 ≤ K.rSep := le_trans (by unfold cRad; positivity) K.rSep_ge
  have hlogb : 1 ≤ Real.logb 3 (4 * K.rSep + 4) := by
    rw [← Real.logb_self_eq_one (show (1 : ℝ) < 3 by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith only [hr])
  have hc : 0 ≤ K.cSharp α := by
    unfold DimensionalConstants.cSharp
    have := K.tau_pos S.one_lt_alpha
    have : 0 < Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
      Real.logb_pos (by norm_num) (by linarith only [K.two_le_cShell, hr])
    positivity
  have hcs : K.cSharp α ≤ 1 := by
    have hp : 1 ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have h₁ := le_mul_of_one_le_left hc hp
    have h₂ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) d) hc) hlogb
    have h₃ := (ScaleParameters.cSharp_log_bounds (K := K) hd S.one_lt_alpha).1
    linarith only [h₁, h₂, h₃, K.tau_bounds (α := α) |>.1]
  have hlog : Real.log (S.r n) = (S.m n : ℝ) * Real.log 3 := by
    rw [ScaleParameters.r, Real.log_pow]
  have hn := (S.capN_lt hm n).2
  rw [Real.logb, hlog, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'] at hn
  have hm₁ : (1 : ℝ) ≤ S.m n := by
    rw [ScaleParameters.m, mShifted_eq_exponent]
    exact_mod_cast S.one_le_mBase.trans
      ((Nat.le_add_right _ _).trans
        (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase (n + 2)))
  have hn' : 20 + (S.capN (n + 4) : ℝ) ≤ 22.5 * S.m n := by
    have hh := mul_le_mul_of_nonneg_right hcs (Nat.cast_nonneg (α := ℝ) (S.m n))
    linarith only [hn, hh, hm₁]
  push_cast
  calc
    _ ≤ (6 * (3 : ℝ) ^ d) * (22.5 * S.m n) :=
      mul_le_mul_of_nonneg_left hn' (by positivity)
    _ = _ := by
      rw [hlog]
      have h₃ := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
      field_simp
      ring

/-- **(b), caps** `(e.rep.caps)` (Section 13): `W₁² (4 R_sep + 4)^{W₁} ≤ r^{.001τ}`,
`H₀^{W₀} ≤ r^{.0005τ}`, `W₁ ≤ C log r`, `r = r_n`, `n ≥ 8`. -/
theorem merge_caps :
    ForParametersC fun C (p : ConstructionParams d) => ∀ n : ℕ, 8 ≤ n →
      ((p.capW1 n : ℝ) ^ 2 * (4 * p.K.rSep + 4) ^ p.capW1 n ≤ p.S.r n ^ (0.001 * p.K.tau p.α)) ∧
      ((2 * p.K.cShell) ^ p.capW0 n ≤ p.S.r n ^ (0.0005 * p.K.tau p.α)) ∧
      ((p.capW1 n : ℝ) ≤ C * Real.log (p.S.r n)) := by
  refine ⟨135 * (3 : ℝ) ^ d / Real.log 3, forParameters_of_baseThreshold ?_⟩
  intro K E α hα hαd
  have hd := dim_ge_three hα hαd
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_cap_powers (K := K) hd hα
  refine ⟨max M 40, fun S hm η Lam _ _ n _ => ?_⟩
  exact ⟨(hM S ((le_max_left _ _).trans hm) n).1,
    (hM S ((le_max_left _ _).trans hm) n).2,
    capW1_uniform_log S hd ((le_max_right _ _).trans hm) n⟩

end IsotropicDrift.Construction
