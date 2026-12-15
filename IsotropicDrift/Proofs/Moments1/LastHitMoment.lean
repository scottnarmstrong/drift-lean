/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Order.Interval.Finset.Nat
public import IsotropicDrift.Proofs.Moments1.LastHitWeights
import IsotropicDrift.Proofs.Moments1.LastHitBoundAE
import IsotropicDrift.Proofs.Moments1.LastHitHolder
import IsotropicDrift.Proofs.Moments1.LastHitAbstract
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # `E[2 M_t^Υ] ≤ 4 · 2^Υ` from the last-hit partition (Section 14)

The partition of `last_hit_bound`, the no-hit term by Hölder with the weights `w_j` and the
hit terms by `hit_term_le`; the scale inequalities enter as the hypotheses `hsmall` (the no-hit
factor, Section 14: `exp (2 ∑ r_s^{-Υδ₁/2}) ≤ 1 + 10⁻³`) and `hsum` (the sum over the hit dates is at most
`1/2`, Section 14).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace IsotropicDrift.Moments1

theorem last_hit_moment_abstract {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (t : ℕ) (Υ : ℝ) (hΥ : 0 ≤ Υ)
    (M Z G Y : ℕ → Ω → ℝ≥0∞) (E : ℕ → Set Ω) (b : Ω → ℕ) (a y g : ℕ → ℝ)
    (hM0 : ∀ ω, M 0 ω = 1) (hM : ∀ j ∈ Icc 9 t, AEMeasurable (M j) P)
    (hZ : ∀ j ∈ Icc 9 t, AEMeasurable (Z j) P) (hE : ∀ j ∈ Icc 9 t, NullMeasurableSet (E j) P)
    (hdate : ∀ ω, b ω = 0 ∨ b ω ∈ Icc 9 t ∧ ω ∈ E (b ω))
    (hstep : ∀ ω, M t ω ≤ 2 * M (b ω) ω * ∏ j ∈ (Icc 9 t).filter (b ω < ·), Z j ω)
    (hG : ∀ k ∈ Icc 9 t, AEMeasurable (G k) P) (hY : ∀ k ∈ Icc 9 t, AEMeasurable (Y k) P)
    (ha : ∀ j ∈ Icc 9 t, 0 ≤ a j)
    (hZmom : ∀ j ∈ Icc 9 t,
      ∫⁻ ω, Z j ω ^ (Υ / lastHitWeight j) ∂P ≤ ENNReal.ofReal (1 + a j))
    (hsmall : Real.exp (∑ j ∈ Icc 9 t, a j) ≤ 1 + 1 / 1000)
    (hhit : ∀ k ∈ Icc 9 t, ∀ ω, (E k).indicator (fun w => M k w ^ Υ) ω ≤
      (2 : ℝ≥0∞) ^ Υ * G k ω ^ (7 / 16 : ℝ) * Y k ω)
    (hGint : ∀ k ∈ Icc 9 t, ∫⁻ ω, G k ω ∂P ≤ ENNReal.ofReal (g k))
    (hYint : ∀ k ∈ Icc 9 t, (∫⁻ ω, Y k ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (y k))
    (hy : ∀ k ∈ Icc 9 t, 0 ≤ y k) (hg : ∀ k ∈ Icc 9 t, 0 ≤ g k)
    (hsum : ∑ k ∈ Icc 9 t, 2 ^ Υ * y k * g k ^ (7 / 16 : ℝ) * (1 + 1 / 1000) ≤ 1 / 2) :
    ∫⁻ ω, 2 * M t ω ^ Υ ∂P ≤ ENNReal.ofReal (4 * 2 ^ Υ) := by
  have hLH := last_hit_bound_ae P t Υ M Z E b hΥ hM0 hM hZ hE hdate hstep
  have hw : ∑ j ∈ Icc 9 t, lastHitWeight j ≤ 1 :=
    (sum_lastHitWeight_le t).trans (by norm_num)
  have hno := no_hit_le P Υ Z a (Icc 9 t) (fun j hj => hZ j hj) hw ha hZmom
  have hexp : ENNReal.ofReal (Real.exp (∑ j ∈ Icc 9 t, a j)) ≤ ENNReal.ofReal (1 + 1 / 1000) :=
    ENNReal.ofReal_le_ofReal hsmall
  have hhitk : ∀ k ∈ Icc 9 t, ∫⁻ ω, (E k).indicator
      (fun w => M k w ^ Υ * ∏ j ∈ (Icc 9 t).filter (k < ·), Z j w ^ Υ) ω ∂P ≤
      ENNReal.ofReal (2 ^ Υ * y k * g k ^ (7 / 16 : ℝ) * (1 + 1 / 1000)) := by
    intro k hk
    refine (hit_term_le P t k hk Υ hΥ M Z G Y E a (y k) (g k)
      (fun j hj => hZ j hj) (hG k hk) (hY k hk) ha hZmom (hhit k hk)
      (hGint k hk) (hYint k hk)).trans ?_
    have h2 : (2 : ℝ≥0∞) ^ Υ = ENNReal.ofReal (2 ^ Υ) := by
      rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos (by norm_num)]
    have hy' := hy k hk
    have hg' := hg k hk
    have hgp : 0 ≤ g k ^ (7 / 16 : ℝ) := Real.rpow_nonneg hg' _
    have hexp0 := (Real.exp_pos (∑ j ∈ Icc 9 t, a j)).le
    have hpos : (0 : ℝ) ≤ 2 ^ Υ := by positivity
    have hexpand : ENNReal.ofReal (2 ^ Υ * (y k * g k ^ (7 / 16 : ℝ) *
        Real.exp (∑ j ∈ Icc 9 t, a j))) = ENNReal.ofReal (2 ^ Υ) *
          (ENNReal.ofReal (y k) * ENNReal.ofReal (g k) ^ (7 / 16 : ℝ) *
            ENNReal.ofReal (Real.exp (∑ j ∈ Icc 9 t, a j))) := by
      rw [ENNReal.ofReal_mul hpos, ENNReal.ofReal_mul (mul_nonneg hy' hgp),
        ENNReal.ofReal_mul hy', ENNReal.ofReal_rpow_of_nonneg hg' (by norm_num)]
    rw [h2, ← hexpand]
    apply ENNReal.ofReal_le_ofReal
    calc 2 ^ Υ * (y k * g k ^ (7 / 16 : ℝ) * Real.exp (∑ j ∈ Icc 9 t, a j))
        ≤ 2 ^ Υ * (y k * g k ^ (7 / 16 : ℝ) * (1 + 1 / 1000)) := by gcongr
      _ = _ := by ring
  have hsumhit : ∑ k ∈ Icc 9 t, ∫⁻ ω, (E k).indicator
      (fun w => M k w ^ Υ * ∏ j ∈ (Icc 9 t).filter (k < ·), Z j w ^ Υ) ω ∂P ≤
      ENNReal.ofReal (1 / 2) := by
    refine (sum_le_sum hhitk).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k hk => by
      have := hy k hk; have := hg k hk; positivity]
    exact ENNReal.ofReal_le_ofReal hsum
  have hbr : (∫⁻ ω, ∏ j ∈ Icc 9 t, Z j ω ^ Υ ∂P) + ∑ k ∈ Icc 9 t, ∫⁻ ω, (E k).indicator
      (fun w => M k w ^ Υ * ∏ j ∈ (Icc 9 t).filter (k < ·), Z j w ^ Υ) ω ∂P ≤
      ENNReal.ofReal 2 := by
    calc _ ≤ ENNReal.ofReal (1 + 1 / 1000) + ENNReal.ofReal (1 / 2) :=
          add_le_add (hno.trans hexp) hsumhit
      _ = ENNReal.ofReal (1 + 1 / 1000 + 1 / 2) :=
          (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by norm_num)
  refine hLH.trans ?_
  have h2 : (2 : ℝ≥0∞) ^ Υ = ENNReal.ofReal (2 ^ Υ) := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  calc _ ≤ 2 * (2 : ℝ≥0∞) ^ Υ * ENNReal.ofReal 2 := by gcongr
    _ = ENNReal.ofReal (4 * 2 ^ Υ) := by
        rw [h2, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end IsotropicDrift.Moments1

end
