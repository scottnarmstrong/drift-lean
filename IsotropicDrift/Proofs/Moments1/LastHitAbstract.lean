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
import IsotropicDrift.Foundations.MomentComb.LastHit
import IsotropicDrift.Proofs.Moments1.LastHitHolder
import IsotropicDrift.Proofs.Moments1.HolderSlack
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The last-hit argument of Step 1, in abstract form (Section 14)

Given the stage factors `Z_j`, the hit bound `1_{E_b} M_b^Υ ≤ 2^Υ G_b^{7/16} Y_b` of (e.mom.chain)
(where `G_b = 1_{𝒲_b} H₀^{(16/7) Υ N_b}`), the moment bounds of `l.contact` and the scale
inequalities, `E[2 M_t^Υ] ≤ 4 · 2^Υ` (Section 14): `last_hit_bound` for the partition and Hölder's
inequality with exponents `2`, `16/7` and `1/w_j` for the terms.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace IsotropicDrift.Moments1

/-- One hit term of (e.mom.last): Hölder with exponents `2`, `16/7`, `1/w_j` (Section 14). -/
theorem hit_term_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (t k : ℕ) (hk : k ∈ Icc 9 t) (Υ : ℝ) (hΥ : 0 ≤ Υ) (M Z G Y : ℕ → Ω → ℝ≥0∞) (E : ℕ → Set Ω)
    (a : ℕ → ℝ) (y g : ℝ)
    (hZ : ∀ j ∈ Icc 9 t, AEMeasurable (Z j) P) (hG : AEMeasurable (G k) P)
    (hY : AEMeasurable (Y k) P) (ha : ∀ j ∈ Icc 9 t, 0 ≤ a j)
    (hZmom : ∀ j ∈ Icc 9 t, ∫⁻ ω, Z j ω ^ (Υ / lastHitWeight j) ∂P ≤ ENNReal.ofReal (1 + a j))
    (hhit : ∀ ω, (E k).indicator (fun w => M k w ^ Υ) ω ≤
      (2 : ℝ≥0∞) ^ Υ * G k ω ^ (7 / 16 : ℝ) * Y k ω)
    (hGint : ∫⁻ ω, G k ω ∂P ≤ ENNReal.ofReal g)
    (hYint : (∫⁻ ω, Y k ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal y) :
    ∫⁻ ω, (E k).indicator
        (fun w => M k w ^ Υ * ∏ j ∈ (Icc 9 t).filter (k < ·), Z j w ^ Υ) ω ∂P ≤
      (2 : ℝ≥0∞) ^ Υ * (ENNReal.ofReal y * ENNReal.ofReal g ^ (7 / 16 : ℝ) *
        ENNReal.ofReal (Real.exp (∑ j ∈ Icc 9 t, a j))) := by
  classical
  set D' := (Icc 9 t).filter (k < ·) with hD'
  have hk9 : 9 ≤ k := (mem_Icc.mp hk).1
  have h0 : (0 : ℕ) ∉ D' := by
    simp only [hD', mem_filter, mem_Icc]; omega
  have h1 : (1 : ℕ) ∉ D' := by
    simp only [hD', mem_filter, mem_Icc]; omega
  have h10 : (1 : ℕ) ∉ insert 0 D' := by simp [h1]
  have hD'sub : D' ⊆ Icc 9 t := filter_subset _ _
  have hj01 : ∀ j ∈ D', j ≠ 0 ∧ j ≠ 1 := fun j hj =>
    ⟨fun h => h0 (h ▸ hj), fun h => h1 (h ▸ hj)⟩
  let F : ℕ → Ω → ℝ≥0∞ := fun i ω =>
    if i = 0 then Y k ω ^ (2 : ℝ) else if i = 1 then G k ω else Z i ω ^ (Υ / lastHitWeight i)
  let q : ℕ → ℝ := fun i => if i = 0 then 1 / 2 else if i = 1 then 7 / 16 else lastHitWeight i
  have hF0 : ∀ ω, F 0 ω = Y k ω ^ (2 : ℝ) := fun ω => by simp [F]
  have hF1 : ∀ ω, F 1 ω = G k ω := fun ω => by simp [F]
  have hFj : ∀ j ∈ D', ∀ ω, F j ω = Z j ω ^ (Υ / lastHitWeight j) := fun j hj ω => by
    simp [F, (hj01 j hj).1, (hj01 j hj).2]
  have hq0v : q 0 = 1 / 2 := by simp [q]
  have hq1v : q 1 = 7 / 16 := by simp [q]
  have hqj : ∀ j ∈ D', q j = lastHitWeight j := fun j hj => by
    simp [q, (hj01 j hj).1, (hj01 j hj).2]
  let s : Finset ℕ := insert 1 (insert 0 D')
  have hDprod : ∀ ω, ∏ j ∈ D', F j ω ^ q j = ∏ j ∈ D', Z j ω ^ Υ := fun ω =>
    prod_congr rfl fun j hj => by rw [hFj j hj, hqj j hj, rpow_div_weight_rpow]
  have hpoint : ∀ ω, (E k).indicator
      (fun w => M k w ^ Υ * ∏ j ∈ D', Z j w ^ Υ) ω ≤
        (2 : ℝ≥0∞) ^ Υ * ∏ i ∈ s, F i ω ^ q i := by
    intro ω
    have hprod : ∏ i ∈ s, F i ω ^ q i =
        G k ω ^ (7 / 16 : ℝ) * (Y k ω * ∏ j ∈ D', Z j ω ^ Υ) := by
      rw [show s = insert 1 (insert 0 D') from rfl, prod_insert h10, prod_insert h0,
        hDprod, hF0, hF1, hq0v, hq1v, ← ENNReal.rpow_mul]
      norm_num
    rw [hprod]
    by_cases hω : ω ∈ E k
    · rw [Set.indicator_of_mem hω]
      have := hhit ω
      rw [Set.indicator_of_mem hω] at this
      calc M k ω ^ Υ * ∏ j ∈ D', Z j ω ^ Υ
          ≤ ((2 : ℝ≥0∞) ^ Υ * G k ω ^ (7 / 16 : ℝ) * Y k ω) * ∏ j ∈ D', Z j ω ^ Υ := by
            gcongr
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hω]
      exact bot_le
  have hmeas : ∀ i ∈ s, AEMeasurable (F i) P := by
    intro i hi
    simp only [s, mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact (funext hF1 ▸ hG : AEMeasurable (F 1) P)
    · exact (funext hF0 ▸ hY.pow_const _ : AEMeasurable (F 0) P)
    · exact (funext (hFj i hi) ▸ (hZ i (hD'sub hi)).pow_const _ : AEMeasurable (F i) P)
  have hq0 : ∀ i ∈ s, 0 ≤ q i := by
    intro i hi
    simp only [s, mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · rw [hq1v]; norm_num
    · rw [hq0v]; norm_num
    · rw [hqj i hi]; exact (lastHitWeight_pos i).le
  have hsum : ∑ i ∈ s, q i ≤ 1 := by
    rw [show s = insert 1 (insert 0 D') from rfl, sum_insert h10, sum_insert h0, hq0v, hq1v]
    have hD'w : ∑ i ∈ D', q i ≤ 1 / 900 := by
      calc ∑ i ∈ D', q i = ∑ i ∈ D', lastHitWeight i :=
            sum_congr rfl fun j hj => hqj j hj
        _ ≤ ∑ i ∈ Icc 9 t, lastHitWeight i :=
            sum_le_sum_of_subset_of_nonneg hD'sub fun i _ _ => (lastHitWeight_pos i).le
        _ ≤ 1 / 900 := sum_lastHitWeight_le t
    linarith only [hD'w]
  have hHolder := lintegral_prod_pow_le_of_sum_le_one (μ := P) s hmeas hq0 hsum
  have hprodbound : ∏ i ∈ s, (∫⁻ ω, F i ω ∂P) ^ q i ≤
      ENNReal.ofReal y * ENNReal.ofReal g ^ (7 / 16 : ℝ) *
        ENNReal.ofReal (Real.exp (∑ j ∈ Icc 9 t, a j)) := by
    rw [show s = insert 1 (insert 0 D') from rfl, prod_insert h10, prod_insert h0]
    have hrest : ∏ j ∈ D', (∫⁻ ω, F j ω ∂P) ^ q j =
        ∏ j ∈ D', (∫⁻ ω, Z j ω ^ (Υ / lastHitWeight j) ∂P) ^ lastHitWeight j :=
      prod_congr rfl fun j hj => by simp_rw [hFj j hj, hqj j hj]
    rw [hrest]
    have hfac := prod_moment_factor_le P Υ Z a hD'sub ha hZmom
    simp_rw [hF0, hF1, hq0v, hq1v]
    calc (∫⁻ ω, G k ω ∂P) ^ (7 / 16 : ℝ) *
          ((∫⁻ ω, Y k ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
            ∏ j ∈ D', (∫⁻ ω, Z j ω ^ (Υ / lastHitWeight j) ∂P) ^ lastHitWeight j)
        ≤ ENNReal.ofReal g ^ (7 / 16 : ℝ) * (ENNReal.ofReal y *
            ENNReal.ofReal (Real.exp (∑ j ∈ Icc 9 t, a j))) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hGint (by norm_num)) (mul_le_mul' hYint hfac)
      _ = _ := by ring
  calc ∫⁻ ω, (E k).indicator
        (fun w => M k w ^ Υ * ∏ j ∈ D', Z j w ^ Υ) ω ∂P
      ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ Υ * ∏ i ∈ s, F i ω ^ q i ∂P := lintegral_mono hpoint
    _ = (2 : ℝ≥0∞) ^ Υ * ∫⁻ ω, ∏ i ∈ s, F i ω ^ q i ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hΥ (by norm_num))]
    _ ≤ _ := by gcongr; exact hHolder.trans hprodbound

end IsotropicDrift.Moments1

end
