/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.ScaleFormulas
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales

/-! # Scale comparisons used by the repair consequences -/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

theorem forParameters_imp₂ {P Q R : ConstructionParams d → Prop}
    (hP : ForParameters P) (hQ : ForParameters Q)
    (h : ∀ p, P p → Q p → R p) : ForParameters R := by
  unfold ForParameters EventuallyDim EventuallyScales at *
  iterate 8
    filter_upwards [hP, hQ] with _ hP hQ
  intro K hA hEff hSep hShell h0 E hB hCap hDep α hα hd
  specialize hP K hA hEff hSep hShell h0 E hB hCap hDep α hα hd
  specialize hQ K hA hEff hSep hShell h0 E hB hCap hDep α hα hd
  iterate 2
    filter_upwards [hP, hQ] with _ hP hQ
  intro S hS Lam hLam hLamη
  exact h _ (hP S hS Lam hLam hLamη) (hQ S hS Lam hLam hLamη)

theorem repair_dim_ge_three (hα : 1 < α) (hαd : α ≤ d / 2) : 3 ≤ d := by
  by_contra! hd
  have hd' : (d : ℝ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
  linarith only [hα, hαd, hd']

theorem repair_sep_ge_six (K : DimensionalConstants d) : 6 ≤ K.rSep := by
  have h := K.rSep_ge
  have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
  unfold cRad at h
  linarith only [h, hp]

private theorem radius_eq (S : ScaleParameters K α) (n : ℕ) :
    S.r n = Scales.radius (K.tau α) S.mBase (n + 2) := by
  rw [ScaleParameters.r, ScaleParameters.m, Scales.radius, mShifted_eq_exponent]

private theorem ratio_eq (S : ScaleParameters K α) (n : ℕ) :
    S.bigL n = Scales.scaleRatio (K.tau α) S.mBase (n + 2) := by
  have ht := K.tau_pos S.one_lt_alpha
  have hle := (Scales.exponent_strictMono ht S.one_le_mBase).monotone (Nat.le_succ (n + 2))
  rw [ScaleParameters.bigL, radius_eq, radius_eq, Scales.radius, Scales.radius, Scales.scaleRatio,
    show n + 2 + 1 = n + 1 + 2 by omega, div_eq_mul_inv]
  exact (pow_sub₀ (3 : ℝ) (by norm_num) hle).symm

theorem repair_entrance_ratio (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (n : ℕ) :
    S.r n ^ (K.tau α / 2) ≤ S.bigL n ∧ S.bigL n ≤ 3 * S.r n ^ (K.tau α / 2) := by
  rw [radius_eq, ratio_eq]
  exact (Scales.entrance_a (K.tau_pos S.one_lt_alpha) K.tau_bounds.1 hm).1 _

theorem repair_entrance_eight (S : ScaleParameters K α) (hm : 40 ≤ S.mBase)
    (n : ℕ) (hn : 8 ≤ n) :
    (3 : ℝ) ^ (-10 : ℝ) * S.r n ^ (1 - 4 * K.tau α) ≤ S.r (n + 1 - 9) ∧
      S.r (n + 1 - 9) ≤ S.r n ^ (1 - 3.92 * K.tau α) := by
  rw [radius_eq S n, radius_eq, show n + 1 - 9 + 2 = n + 2 - 8 by omega]
  exact (Scales.entrance_a (K.tau_pos S.one_lt_alpha) K.tau_bounds.1 hm).2.1 _ (by omega)

theorem repair_radius_next (S : ScaleParameters K α) (n : ℕ) :
    S.r (n + 1) = S.bigL n * S.r n := by
  rw [ScaleParameters.bigL, div_mul_cancel₀ _ (hierarchy_radius_pos S n).ne']

end IsotropicDrift.Construction
