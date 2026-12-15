/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Partition by the last hit -/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace IsotropicDrift.Foundations.MomentComb

/-- The partition in Section 14 (e.mom.last).
The value `b ω` is the last hit date, with sentinel `0` for no hit. The estimate
`hstep` is the product of the stages after that date, and `hdate` allows the
exact last-hit event to be enlarged to the corresponding hit event `E`.
Dates before nine have factor one and are omitted. -/
theorem last_hit_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (t : ℕ) (p : ℝ) (M Z : ℕ → Ω → ℝ≥0∞) (E : ℕ → Set Ω) (b : Ω → ℕ)
    (hp : 0 ≤ p) (hM0 : ∀ ω, M 0 ω = 1)
    (hM : ∀ j ∈ Icc 9 t, Measurable (M j)) (hZ : ∀ j ∈ Icc 9 t, Measurable (Z j))
    (hE : ∀ j ∈ Icc 9 t, MeasurableSet (E j))
    (hdate : ∀ ω, b ω = 0 ∨ b ω ∈ Icc 9 t ∧ ω ∈ E (b ω))
    (hstep : ∀ ω, M t ω ≤ 2 * M (b ω) ω * ∏ j ∈ (Icc 9 t).filter (b ω < ·), Z j ω) :
    (∫⁻ ω, 2 * M t ω ^ p ∂P) ≤ 2 * (2 : ℝ≥0∞) ^ p *
      ((∫⁻ ω, ∏ j ∈ Icc 9 t, Z j ω ^ p ∂P) +
      ∑ k ∈ Icc 9 t, ∫⁻ ω,
        (E k).indicator (fun w => M k w ^ p * ∏ j ∈ (Icc 9 t).filter (k < ·), Z j w ^ p) ω ∂P) := by
  classical
  let D := Icc 9 t
  let Ztail (k : ℕ) (ω : Ω) := ∏ j ∈ D.filter (k < ·), Z j ω ^ p
  let noHit (ω : Ω) := ∏ j ∈ D, Z j ω ^ p
  let hit (k : ℕ) := (E k).indicator (fun ω => M k ω ^ p * Ztail k ω)
  let c : ℝ≥0∞ := 2 * (2 : ℝ≥0∞) ^ p
  have hno : Measurable noHit :=
    Finset.measurable_fun_prod D (fun j hj => (hZ j hj).pow_const p)
  have hm (k : ℕ) (hk : k ∈ D) : Measurable (hit k) :=
    ((hM k hk).pow_const p |>.mul (Finset.measurable_fun_prod _ fun j hj =>
      (hZ j (mem_filter.mp hj).1).pow_const p)).indicator (hE k hk)
  change _ ≤ c * ((∫⁻ ω, noHit ω ∂P) + ∑ k ∈ D, ∫⁻ ω, hit k ω ∂P)
  calc
    _ ≤ ∫⁻ ω, c * (noHit ω + ∑ k ∈ D, hit k ω) ∂P := by
      apply lintegral_mono
      intro ω
      have h := ENNReal.rpow_le_rpow (hstep ω) hp
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.mul_rpow_of_nonneg _ _ hp,
        ← ENNReal.prod_rpow_of_nonneg hp] at h
      refine (mul_le_mul_of_nonneg_left h bot_le).trans ?_
      change 2 * (2 ^ p * M (b ω) ω ^ p * Ztail (b ω) ω) ≤ _
      calc
        _ = c * (M (b ω) ω ^ p * Ztail (b ω) ω) := by dsimp only [c]; ac_rfl
        _ ≤ _ := ?_
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      rcases hdate ω with hzero | ⟨hb, he⟩
      · have hfilter : D.filter (0 < ·) = D := by
          apply filter_eq_self.mpr
          intro j hj
          exact (by decide : 0 < 9).trans_le (mem_Icc.mp hj).1
        rw [hzero, hM0, ENNReal.one_rpow, one_mul]
        simpa only [Ztail, hfilter, noHit] using
          (le_add_of_nonneg_right (show 0 ≤ ∑ k ∈ D, hit k ω from bot_le) :
            noHit ω ≤ noHit ω + ∑ k ∈ D, hit k ω)
      · have hhit : hit (b ω) ω = M (b ω) ω ^ p * Ztail (b ω) ω :=
          Set.indicator_of_mem he _
        rw [← hhit]
        exact (single_le_sum (f := fun k => hit k ω) (fun _ _ => bot_le) hb).trans
          (le_add_of_nonneg_left bot_le)
    _ = _ := by
      have hmeas : Measurable (fun ω => noHit ω + ∑ k ∈ D, hit k ω) :=
        hno.add (Finset.measurable_fun_sum D hm)
      rw [lintegral_const_mul _ hmeas, lintegral_add_left hno, lintegral_finsetSum D hm]

end IsotropicDrift.Foundations.MomentComb

end
