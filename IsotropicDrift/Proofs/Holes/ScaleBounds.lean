/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# Scale bounds used in the geometry of holes
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- The standing scale prefix preserves implications at fixed parameters. -/
theorem ForHierarchyScales.mono
    {P Q : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ForHierarchyScales d P)
    (f : ∀ K α S, P K α S → Q K α S) : ForHierarchyScales d Q := by
  unfold ForHierarchyScales EventuallyDim EventuallyScales at h ⊢
  filter_upwards [h] with γA h
  filter_upwards [h] with cEff h
  filter_upwards [h] with rSep h
  filter_upwards [h] with cShell h
  filter_upwards [h] with cB h
  filter_upwards [h] with cCap h
  filter_upwards [h] with cDep h
  filter_upwards [h] with c0 h
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize h K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [h] with m h
  filter_upwards [h] with η h
  intro S hm
  exact f K α S (h S hm)

/-- Two standing scale conclusions hold jointly at sufficiently large scales. -/
theorem ForHierarchyScales.and
    {P Q : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (hp : ForHierarchyScales d P) (hq : ForHierarchyScales d Q) :
    ForHierarchyScales d fun K α S => P K α S ∧ Q K α S := by
  unfold ForHierarchyScales EventuallyDim EventuallyScales at hp hq ⊢
  filter_upwards [hp, hq] with γA hp hq
  filter_upwards [hp, hq] with cEff hp hq
  filter_upwards [hp, hq] with rSep hp hq
  filter_upwards [hp, hq] with cShell hp hq
  filter_upwards [hp, hq] with cB hp hq
  filter_upwards [hp, hq] with cCap hp hq
  filter_upwards [hp, hq] with cDep hp hq
  filter_upwards [hp, hq] with c0 hp hq
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize hp K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize hq K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [hp, hq] with m hp hq
  filter_upwards [hp, hq] with η hp hq
  intro S hm
  exact ⟨hp S hm, hq S hm⟩

theorem holeScale_radius_mono (S : ScaleParameters K α) : Monotone S.r := by
  intro i j hij
  simp only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent]
  exact pow_le_pow_right₀ (by norm_num)
    ((Scales.exponent_strictMono (hierarchy_tau_pos S.one_lt_alpha)
      S.one_le_mBase).monotone (Nat.add_le_add_right hij 2))

private theorem pow_base_le_radius_zero (S : ScaleParameters K α) :
    (3 : ℝ) ^ S.mBase ≤ S.r 0 := by
  simp only [ScaleParameters.r, ScaleParameters.m, Nat.zero_add, mShifted_eq_exponent]
  apply pow_le_pow_right₀ (by norm_num)
  exact (Scales.exponent_strictMono (hierarchy_tau_pos S.one_lt_alpha)
    S.one_le_mBase).monotone (Nat.zero_le 2)

theorem holeScale_small_threshold (K : DimensionalConstants d) (α : ℝ) (hα : 1 < α)
    {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase →
      gHole S < e ∧ S.r 0 ^ (-(2.25 * K.tau α)) < 1 / 3 := by
  have hτ := hierarchy_tau_pos (K := K) hα
  have hbase : Tendsto (fun m : ℕ => (3 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  let A := 2 * cRad d * cAttach d
  have hA : 0 < A := by
    unfold A cRad cAttach mAttach
    positivity
  have h₁ := ((tendsto_rpow_neg_atTop (show 0 < K.tau α / 4 by positivity)).comp
    hbase).eventually (eventually_lt_nhds (div_pos he hA))
  have h₂ := ((tendsto_rpow_neg_atTop (show 0 < 2.25 * K.tau α by positivity)).comp
    hbase).eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 3 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h₁.and h₂)
  refine ⟨N, fun S hS => ?_⟩
  obtain ⟨ha, hb⟩ := hN S.mBase hS
  have hle := pow_base_le_radius_zero S
  have hp : (0 : ℝ) < 3 ^ S.mBase := by positivity
  constructor
  · change A * S.r 0 ^ (-(K.tau α) / 4) < e
    rw [neg_div]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp hle (neg_nonpos.mpr (by positivity)))
      hA.le).trans_lt ((lt_div_iff₀' hA).mp ha)
  · exact (Real.rpow_le_rpow_of_nonpos hp hle (neg_nonpos.mpr (by positivity))).trans_lt hb

theorem holeScale_small {e : ℝ} (he : 0 < e) :
    ForHierarchyScales d fun K α S => gHole S < e ∧ S.r 0 ^ (-(2.25 * K.tau α)) < 1 / 3 :=
  forHierarchyScales_of_threshold 0 fun K _ α hα _ => holeScale_small_threshold K α hα he

end IsotropicDrift.Construction

end
