/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Comparing two constants on a set of positive measure (Section 9)

If `‖l - m‖_{L¹(S)} ≤ A` and `‖l - a‖_{L¹(S)} ≤ A'` then `|m - a| μ(S) ≤ A + A'`; with
`μ(S) ≥ c > 0` this is `|m - a| ≤ (A + A')/c`.
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

theorem abs_sub_mul_measure_le {μ : Measure X} {S : Set X} (hS : μ S ≠ ⊤) {l : X → ℝ}
    (hl : IntegrableOn l S μ) (m a : ℝ) :
    |m - a| * μ.real S ≤ (∫ x in S, |l x - m| ∂μ) + ∫ x in S, |l x - a| ∂μ := by
  have hfin : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS
  have h1 : Integrable (fun x => |l x - m|) (μ.restrict S) :=
    (hl.sub (integrable_const m)).abs
  have h2 : Integrable (fun x => |l x - a|) (μ.restrict S) :=
    (hl.sub (integrable_const a)).abs
  have hpt : ∀ x, |m - a| ≤ |l x - m| + |l x - a| := fun x => by
    calc |m - a| = |(l x - a) - (l x - m)| := by ring_nf
      _ ≤ |l x - a| + |l x - m| := abs_sub _ _
      _ = _ := add_comm _ _
  have h3 : ∫ x in S, |m - a| ∂μ ≤ ∫ x in S, (|l x - m| + |l x - a|) ∂μ :=
    integral_mono (integrable_const _) (h1.add h2) hpt
  rw [integral_add h1 h2] at h3
  have h4 : ∫ x in S, |m - a| ∂μ = |m - a| * μ.real S := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  linarith

/-- With `μ(S) ≥ c > 0`: `|m - a| ≤ (A + A')/c`. -/
theorem abs_sub_le_of_l1 {μ : Measure X} {S : Set X} (hS : μ S ≠ ⊤) {l : X → ℝ}
    (hl : IntegrableOn l S μ) {m a A A' c : ℝ} (hc : 0 < c) (hμ : c ≤ μ.real S)
    (hA : ∫ x in S, |l x - m| ∂μ ≤ A) (hA' : ∫ x in S, |l x - a| ∂μ ≤ A') :
    |m - a| ≤ (A + A') / c := by
  rw [le_div_iff₀ hc]
  have := abs_sub_mul_measure_le hS hl m a
  calc |m - a| * c ≤ |m - a| * μ.real S := mul_le_mul_of_nonneg_left hμ (abs_nonneg _)
    _ ≤ _ := this
    _ ≤ A + A' := add_le_add hA hA'

end IsotropicDrift.Foundations.HarnackTools
