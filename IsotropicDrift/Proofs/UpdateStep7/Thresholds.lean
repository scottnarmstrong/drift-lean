/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStep7.Numerics
public import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
import IsotropicDrift.Proofs.UpdateBounds.ScaleArith
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# `p.update`, Step 7: the large-scale thresholds

The two eventual inequalities of Step 7: `3^{⌊(m_{n+1}-m_n)/n_sub⌋} ≥ 20 n_sub` (so that
`R_{-1} ≤ 54 T`) and `2 d C_b ≤ 9·10⁻¹⁰ r_n^{12τ}` (the passing condition).
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction.UpdateStep7

variable {d : ℕ}

/-- A threshold in the base exponent, uniform in `η`, is a statement of the eventual prefix. -/
theorem BAt.of_threshold {Φ : ∀ (K : DimensionalConstants d) (_ : ExtraConstants d) (α : ℝ),
      ScaleParameters K α → ℝ → Prop}
    (h : ∀ (K : DimensionalConstants d) (E : ExtraConstants d) (α : ℝ), 1 < α →
      ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ η, Φ K E α S η) : BAt d Φ := by
  unfold BAt EventuallyDim EventuallyScales
  iterate 8
    refine Eventually.of_forall fun _ => ?_
  intro K _ _ _ _ _ E _ _ _ α hα _
  obtain ⟨M, hM⟩ := h K E α hα
  filter_upwards [eventually_ge_atTop M] with m hm
  exact Eventually.of_forall fun η S hS => hM S (hS ▸ hm) η

theorem mBase_le_m {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (n : ℕ) :
    S.mBase ≤ S.m n := by
  have ht := hierarchy_tau_pos (K := K) S.one_lt_alpha
  have h : ∀ i, S.mBase ≤ S.mShifted i := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have h1 : (S.mShifted i : ℝ) ≤ (1 + K.tau α / 2) * (S.mShifted i : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [ht])
      have h2 : S.mShifted i ≤ S.mShifted (i + 1) := by
        rw [ScaleParameters.mShifted]
        exact_mod_cast h1.trans (Nat.le_ceil _)
      exact ih.trans h2
  exact h (n + 2)

theorem m_step {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (n : ℕ) :
    (1 + K.tau α / 2) * (S.m n : ℝ) ≤ S.m (n + 1) := by
  change (1 + K.tau α / 2) * (S.mShifted (n + 2) : ℝ) ≤ (S.mShifted (n + 2 + 1) : ℝ)
  rw [ScaleParameters.mShifted]
  exact Nat.le_ceil _

/-- `3^{⌊(m_{n+1}-m_n)/n_sub⌋} ≥ 20 n_sub` at a large base exponent. -/
theorem step_ratio_threshold (hd : 0 < d) (K : DimensionalConstants d) (α : ℝ) (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ,
      20 * (nSub d : ℝ) ≤ (3 : ℝ) ^ ((S.m (n + 1) - S.m n) / nSub d) := by
  have ht := hierarchy_tau_pos (K := K) hα
  have hN : 0 < nSub d := by unfold nSub; omega
  refine ⟨⌈40 * (nSub d : ℝ) ^ 2 / K.tau α⌉₊, fun S hS n => ?_⟩
  have hm := UpdateRecords.exponent_mono S (Nat.le_succ n)
  have hb := mBase_le_m S n
  have hstep := m_step S n
  have hS' : 40 * (nSub d : ℝ) ^ 2 / K.tau α ≤ (S.m n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hS.trans hb)
  rw [div_le_iff₀ ht] at hS'
  have hΔ : 20 * (nSub d) * (nSub d) ≤ S.m (n + 1) - S.m n := by
    have h1 : (20 * (nSub d : ℝ) * nSub d : ℝ) ≤ ((S.m (n + 1) - S.m n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm]
      nlinarith only [hS', hstep, ht]
    exact_mod_cast h1
  have hk : 20 * nSub d ≤ (S.m (n + 1) - S.m n) / nSub d := by
    rw [Nat.le_div_iff_mul_le hN]
    nlinarith only [hΔ]
  calc 20 * (nSub d : ℝ) ≤ (3 : ℝ) ^ (20 * nSub d) := by
        exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk

/-- `2 d C_b ≤ 9·10⁻¹⁰ r_n^{12τ}` at a large base exponent. -/
theorem drift_threshold (K : DimensionalConstants d) (E : ExtraConstants d) (α : ℝ) (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ,
      2 * d * E.cDrift ≤ 9 / 10 ^ 10 * S.r n ^ (12 * K.tau α) := by
  have ht := hierarchy_tau_pos (K := K) hα
  obtain ⟨M, hM⟩ := exists_poly_absorb (show 0 < 12 * K.tau α by positivity)
    (2 * d * E.cDrift * 10 ^ 10 / 9)
  refine ⟨M, fun S hS n => ?_⟩
  have h := hM (S.m n) 0 (hS.trans (mBase_le_m S n))
  simp only [Nat.cast_zero, add_zero, mul_one] at h
  have e : S.r n ^ (12 * K.tau α) = (3 : ℝ) ^ (12 * K.tau α * (S.m n : ℝ)) := by
    rw [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [e]
  linarith only [h]

/-- `A ≤ r_n^{τ/2}` at a large base exponent. -/
theorem rpow_threshold (K : DimensionalConstants d) (α : ℝ) (hα : 1 < α) (A : ℝ) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ, A ≤ S.r n ^ (K.tau α / 2) := by
  have ht := hierarchy_tau_pos (K := K) hα
  obtain ⟨M, hM⟩ := exists_poly_absorb (show 0 < K.tau α / 2 by positivity) A
  refine ⟨M, fun S hS n => ?_⟩
  have h := hM (S.m n) 0 (hS.trans (mBase_le_m S n))
  simp only [Nat.cast_zero, add_zero, mul_one] at h
  have e : S.r n ^ (K.tau α / 2) = (3 : ℝ) ^ (K.tau α / 2 * (S.m n : ℝ)) := by
    rw [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [e]
  exact h

end IsotropicDrift.Construction.UpdateStep7

end
