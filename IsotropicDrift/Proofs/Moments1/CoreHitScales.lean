/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Excess.MarkedDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The scale conditions of the core hit geometry (Section 14)

For a large base exponent: `r_n^{.2τ} ≥ 500` (so that `u_j ≥ 500 r_core`) and
`r_n^{-2.25τ} < L_n^{-1/4}` (so that `r̂_ξ < L_n^{-1/4} r_{n+1}`).
-/

public section

namespace IsotropicDrift

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

theorem eventually_core_hit_scales (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ,
      500 ≤ S.r n ^ (0.2 * K.tau α) ∧
        S.r n ^ (-(2.25 * K.tau α)) < S.bigL n ^ (-(1 / 4 : ℝ)) := by
  have ht := K.tau_pos hα
  obtain ⟨M1, H1⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 500
    (show 0 < 0.2 * K.tau α by positivity)
  obtain ⟨M2, H2⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 4
    (show 0 < 8.5 * K.tau α by positivity)
  refine ⟨max (max M1 M2) 40, fun S hS n => ⟨H1 S (by omega) n, ?_⟩⟩
  have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
  have hr1 : 1 ≤ S.r n := one_le_pow₀ (by norm_num)
  have hbd := (Construction.radius_succ_bounds S (by omega) n).2
  have hL : S.bigL n ≤ 3 * S.r n ^ (K.tau α / 2) := by
    unfold ScaleParameters.bigL
    rw [div_le_iff₀ hr]
    linarith only [hbd]
  have hLpos : 0 < S.bigL n := by
    have hr' : 0 < S.r (n + 1) := by unfold ScaleParameters.r; positivity
    exact div_pos hr' hr
  have hlt : S.bigL n < S.r n ^ (9 * K.tau α) := by
    have h4 := H2 S (by omega) n
    have : S.r n ^ (9 * K.tau α) = S.r n ^ (K.tau α / 2) * S.r n ^ (8.5 * K.tau α) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    have hp : 0 < S.r n ^ (K.tau α / 2) := Real.rpow_pos_of_pos hr _
    nlinarith only [hL, h4, this, hp]
  -- `L^{-1/4} > (r^{9τ})^{-1/4} = r^{-2.25τ}`
  have h := Real.rpow_lt_rpow_of_neg hLpos hlt (show (-(1 / 4 : ℝ)) < 0 by norm_num)
  calc S.r n ^ (-(2.25 * K.tau α)) = (S.r n ^ (9 * K.tau α)) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_mul hr.le]
        congr 1
        ring
    _ < _ := h

end IsotropicDrift

end
