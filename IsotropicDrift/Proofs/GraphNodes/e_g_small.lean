/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Params.RemainingRows
import IsotropicDrift.Proofs.FixedObstacle.Scales
import Mathlib.Tactic.IntervalCases

/-!
# Graph node `e.g.small`

Section 7: `g ≤ 10^{-118} d^{-5} C_attach^{-1}` and
`r_k^{τ/4} ≥ r_0^{τ/4} ≥ 10^{100} R_sep^2` for every `k ≥ 0`.

The paper reads the two displays from `e.gamma.star`, `R_sep ≥ 10^9 √d C_rad C_attach` and
`C_rad ≥ 2 d^4`.

* `graphNode_two_mul_pow_four_le_cRad` is `C_rad ≥ 2 d^4`, from the definition of `C_rad`;
* `graphNode_eventually_rSep_ge` places `R_sep ≥ 10^9 √d C_rad C_attach` in the sequential
  choice of the dimensional constants (`R_sep` is chosen large after `d`);
* `graphNode_e_g_small` is the display, for every large base exponent.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.Construction

variable {d : ℕ}

private theorem graphNode_pow_four_le_twelve_pow (n : ℕ) : n ^ 4 ≤ 12 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> norm_num
    have h1 : (n + 1) ^ 4 ≤ 12 * n ^ 4 := by
      have h2 : 2 * (n + 1) ≤ 3 * n := by omega
      have h3 : (2 * (n + 1)) ^ 4 ≤ (3 * n) ^ 4 := Nat.pow_le_pow_left h2 4
      rw [mul_pow, mul_pow] at h3
      omega
    calc (n + 1) ^ 4 ≤ 12 * n ^ 4 := h1
      _ ≤ 12 * 12 ^ n := Nat.mul_le_mul_left _ ih
      _ = 12 ^ (n + 1) := (pow_succ' 12 n).symm

/-- `C_rad ≥ 2 d^4` (Section 7). -/
theorem graphNode_two_mul_pow_four_le_cRad (d : ℕ) : 2 * (d : ℝ) ^ 4 ≤ cRad d := by
  have h : (d : ℝ) ^ 4 ≤ (12 : ℝ) ^ d := by
    exact_mod_cast graphNode_pow_four_le_twelve_pow d
  unfold cRad
  linarith only [h]

/-- The convention `R_sep ≥ 10^9 √d C_rad C_attach` (Section 7) holds in the
sequential choice of the dimensional constants. -/
theorem graphNode_eventually_rSep_ge (d : ℕ) :
    EventuallyDim d fun K _ =>
      10 ^ 9 * Real.sqrt d * cRad d * cAttach d ≤ K.rSep := by
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  filter_upwards [eventually_ge_atTop (10 ^ 9 * Real.sqrt d * cRad d * cAttach d)] with r hr
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  intro K _ _ hK _ _ _ _ _ _
  exact hr.trans_eq hK.symm

/-- **`e.g.small`** (Section 7): for every large base exponent,
`g ≤ 10^{-118} d^{-5} C_attach^{-1}` and `r_k^{τ/4} ≥ r_0^{τ/4} ≥ 10^{100} R_sep^2`. -/
theorem graphNode_e_g_small (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase →
      gHole S ≤ ((10 : ℝ) ^ 118 * (d : ℝ) ^ 5 * cAttach d)⁻¹ ∧
      ∀ k : ℕ, S.r 0 ^ (K.tau α / 4) ≤ S.r k ^ (K.tau α / 4) ∧
        (10 : ℝ) ^ 100 * K.rSep ^ 2 ≤ S.r 0 ^ (K.tau α / 4) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hA : 0 < cAttach d := zero_lt_one.trans_le (one_le_cAttach d)
  have hgStar : 0 < ((10 : ℝ) ^ 118 * (d : ℝ) ^ 5 * cAttach d)⁻¹ :=
    inv_pos.mpr (mul_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos hd' _)) hA)
  obtain ⟨mbar, H⟩ := ScaleParameters.eventually_generation_thresholds (K := K) (α := α) hd hα
    hgStar (vStar := 1) one_pos
  refine ⟨mbar, fun S hS => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := H S hS 0
  have hτ : 0 < K.tau α := K.tau_pos hα
  have hr0 : 0 < S.r 0 := stage_radius_pos S 0
  constructor
  · have he : -(K.tau α) / 4 = -(K.tau α / 4) := neg_div _ _
    unfold gHole gammaStar
    rw [he]
    exact h2
  intro k
  refine ⟨Real.rpow_le_rpow hr0.le ((stage_radius_strictMono S).monotone (Nat.zero_le k))
    (by positivity), ?_⟩
  have hR : 0 < K.rSep := (mul_pos (by norm_num) (cRad_pos d)).trans_le K.rSep_ge
  have hX : 0 < (10 : ℝ) ^ 100 * K.rSep ^ 2 :=
    mul_pos (pow_pos (by norm_num) _) (pow_pos hR _)
  have he : (10 : ℝ) ^ (-100 : ℝ) * K.rSep ^ (-2 : ℝ) =
      ((10 : ℝ) ^ 100 * K.rSep ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg hR.le, mul_inv]
    congr 2
    · rw [← Real.rpow_natCast (10 : ℝ) 100]
      norm_num
    · rw [Real.rpow_two]
  rw [he, Real.rpow_neg hr0.le] at h1
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hr0 _) hX).mp h1

end IsotropicDrift.GraphNodes

end
