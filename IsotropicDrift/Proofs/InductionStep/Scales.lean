/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Proofs.Density.DensityScales
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Density.Scales
import IsotropicDrift.Proofs.Density.Context
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# Scale facts for the induction step

The levels `m_n` increase and `60 r_n ≤ r_{n+1}` (Section 5, "`30 r_n ≤ T/2` as
`L_n ≥ 60`").
-/

public section

open Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The scale facts used by the induction step. -/
structure StepScales (p : ConstructionParams d) : Prop where
  m_mono : ∀ i j, i ≤ j → p.S.m i ≤ p.S.m j
  sixty : ∀ n, 60 * p.S.r n ≤ p.S.r (n + 1)
  r_pos : ∀ n, 0 < p.S.r n

theorem StepScales.r_mono {p : ConstructionParams d} (h : StepScales p) {i j : ℕ} (hij : i ≤ j) :
    p.S.r i ≤ p.S.r j :=
  pow_le_pow_right₀ (by norm_num) (h.m_mono i j hij)

/-- `30 r_k ≤ 9 r_{n+1}` for `k ≤ n` (Section 5). -/
theorem StepScales.reach_le {p : ConstructionParams d} (h : StepScales p) {k n : ℕ}
    (hk : k ≤ n) : 30 * p.S.r k ≤ 9 * p.S.r (n + 1) := by
  have h1 := h.sixty n
  have h2 := h.r_mono hk
  have h3 := h.r_pos (n + 1)
  linarith only [h1, h2, h3]

private theorem mShifted_mono {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) :
    Monotone S.mShifted := by
  apply monotone_nat_of_le_succ
  intro j
  have ht := K.tau_pos S.one_lt_alpha
  show S.mShifted j ≤ ⌈(1 + K.tau α / 2) * (S.mShifted j : ℝ)⌉₊
  have h : (S.mShifted j : ℝ) ≤ (1 + K.tau α / 2) * (S.mShifted j : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) (S.mShifted j)
    nlinarith only [ht, this]
  exact_mod_cast h.trans (Nat.le_ceil _)

theorem stepScales_of_densityScales (p : ConstructionParams d) (h : DensityScales p) :
    StepScales p := by
  refine ⟨fun i j hij => mShifted_mono p.S (Nat.add_le_add_right hij 2), fun n => ?_,
    fun n => by unfold ScaleParameters.r; positivity⟩
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hL := bigL_ge_r_rpow p.S h.1 n
  have h60 : 60 ≤ p.S.bigL n := (h.2.2.1 n).trans hL
  have : p.S.r (n + 1) = p.S.bigL n * p.S.r n := by
    rw [ScaleParameters.bigL, div_mul_cancel₀ _ hr.ne']
  rw [this]
  nlinarith only [h60, hr]

/-- The scale facts hold under the construction prefix. -/
theorem forConstructionsK_stepScales (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p _ _ _ _ _ => StepScales p :=
  (forConstructionsK_context hd).mono fun p _ _ _ _ _ h =>
    stepScales_of_densityScales p h.2.2

end IsotropicDrift.Construction

end
