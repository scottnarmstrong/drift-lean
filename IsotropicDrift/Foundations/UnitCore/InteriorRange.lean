/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.BallVolume
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Passing from shifted Harnack bands to local ranges

In Section 13, the empty-hierarchy Harnack inequality is applied
to positive shifts. The conclusion after passage to the limit is local:
the nonnegative solution either vanishes almost everywhere or is bounded
above and below by positive constants.
-/

public section

open PDE MeasureTheory Filter Set
open scoped Topology

namespace IsotropicDrift.Foundations.UnitCore

/-- A uniform logarithmic band for each positive shift gives either a zero
function or a positive finite range (Section 13). -/
theorem ae_zero_or_bounded_of_shifted_harnack {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : X → ℝ} (hu : ∀ᵐ x ∂μ, 0 ≤ u x) {C : ℝ}
    (hH : ∀ ε : ℝ, 0 < ε → ∃ lo hi : ℝ, hi - lo ≤ C ∧
      ∀ᵐ x ∂μ, Real.log (u x + ε) ∈ Icc lo hi) :
    (∀ᵐ x ∂μ, u x = 0) ∨
      ∃ l k : ℝ, 0 < l ∧ ∀ᵐ x ∂μ, u x ∈ Icc l k := by
  classical
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose lo hi hwidth hbands using fun n : ℕ => hH (ε n) (hε n)
  let S := {x | 0 ≤ u x ∧ ∀ n, Real.log (u x + ε n) ∈ Icc (lo n) (hi n)}
  have hS : ∀ᵐ x ∂μ, x ∈ S := hu.and (ae_all_iff.mpr hbands)
  have hcompare (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) :
      u x ≤ Real.exp C * u y := by
    have hle (n : ℕ) : u x + ε n ≤ Real.exp C * (u y + ε n) := by
      have ha := add_pos_of_nonneg_of_pos hx.1 (hε n)
      have hb := add_pos_of_nonneg_of_pos hy.1 (hε n)
      have hlog : Real.log (u x + ε n) ≤ C + Real.log (u y + ε n) :=
        calc
          _ ≤ hi n := (hx.2 n).2
          _ ≤ C + lo n := by linarith only [hwidth n]
          _ ≤ _ := add_le_add_right (hy.2 n).1 C
      have hp := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_add, Real.exp_log ha, Real.exp_log hb] at hp
    have h₁ : Tendsto (fun n => u x + ε n) atTop (𝓝 (u x)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hlim
    have h₂ : Tendsto (fun n => Real.exp C * (u y + ε n)) atTop
        (𝓝 (Real.exp C * u y)) := by
      simpa only [add_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.add hlim)
    exact le_of_tendsto_of_tendsto' h₁ h₂ hle
  by_cases h : ∃ y ∈ S, 0 < u y
  · obtain ⟨y, hy, hypos⟩ := h
    refine Or.inr ⟨u y / Real.exp C, Real.exp C * u y, div_pos hypos (Real.exp_pos C), ?_⟩
    filter_upwards [hS] with x hx
    exact ⟨(div_le_iff₀ (Real.exp_pos C)).2 ((hcompare y hy x hx).trans_eq (mul_comm _ _)),
      hcompare x hx y hy⟩
  · exact Or.inl (hS.mono fun x hx => le_antisymm (le_of_not_gt (fun hp => h ⟨x, hx, hp⟩)) hx.1)

end IsotropicDrift.Foundations.UnitCore
