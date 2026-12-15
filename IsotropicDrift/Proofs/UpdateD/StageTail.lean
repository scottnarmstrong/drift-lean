/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateD.StageTailArith
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# `p.update`, Step 8: the failure probability of the stage test (Section 11)

`𝒯_n(z) = Contr_n(z) ∩ ⋂_{ν<n_sub} 𝒯^sub_{n,ν}(z)`: the failure probability is at most the sum
of those of the tests, and at a large base scale
`exp(-r^{2δ₁}/2) + n_sub exp(-c₁ r^{1.9δ₁}) ≤ exp(-r^{1.8δ₁})`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.UpdateD

open IsotropicDrift

variable {d : ℕ}

/-- The failure probability of a conjunction of one test and `N` further tests. -/
theorem stage_fail_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ) (A : Ω → Prop)
    (B : ℕ → Ω → Prop) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : P {ω | ¬ A ω} ≤ ENNReal.ofReal a)
    (hB : ∀ ν < N, P {ω | ¬ B ν ω} ≤ ENNReal.ofReal b) :
    P {ω | ¬ (A ω ∧ ∀ ν < N, B ν ω)} ≤ ENNReal.ofReal (a + N * b) := by
  have hsub : {ω | ¬ (A ω ∧ ∀ ν < N, B ν ω)} ⊆
      {ω | ¬ A ω} ∪ ⋃ ν ∈ Finset.range N, {ω | ¬ B ν ω} := by
    intro ω hω
    by_contra h
    rw [Set.mem_union, not_or] at h
    refine hω ⟨?_, fun ν hν => ?_⟩
    · by_contra hA'
      exact h.1 hA'
    · by_contra hB'
      exact h.2 (Set.mem_iUnion₂.mpr ⟨ν, Finset.mem_range.mpr hν, hB'⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hA (measure_biUnion_finset_le _ _)).trans ?_
  have hsum : ∑ ν ∈ Finset.range N, P {ω | ¬ B ν ω} ≤ ∑ _ν ∈ Finset.range N, ENNReal.ofReal b :=
    Finset.sum_le_sum fun ν hν => hB ν (Finset.mem_range.mp hν)
  refine (add_le_add le_rfl hsum).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add ha
    (mul_nonneg (Nat.cast_nonneg _) hb)]

end IsotropicDrift.UpdateD

end
