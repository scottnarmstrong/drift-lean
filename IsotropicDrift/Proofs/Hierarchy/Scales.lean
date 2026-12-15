/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HierarchyFacts
public import IsotropicDrift.Foundations.Scales.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Attachment constants and the terminal generation for a ball
-/

public section

open Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `C_attach = M^J > M^{2d} > C_rad` (Section 7). -/
theorem cRad_lt_mAttach_pow_lt_cAttach (hd : 3 ≤ d) :
    cRad d < mAttach d ^ (2 * d) ∧ mAttach d ^ (2 * d) < cAttach d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 2 ≤ Real.sqrt (2 * ((d : ℝ) + 1)) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith only [hd'])
  have hM : 10 ≤ mAttach d := by unfold mAttach; linarith only [hs]
  constructor
  · have hp : (12 : ℝ) ^ d < 100 ^ d :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have h₁ : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    have h₂ : (9 : ℝ) ≤  (100 / 12) ^ d :=
      (show (9 : ℝ) ≤ (100 / 12) ^ (2 : ℕ) by norm_num).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show (0 : ℝ) ≤ 12 ^ d by positivity)
    rw [← mul_pow] at h₃
    norm_num at h₃
    calc
      cRad d < (100 : ℝ) ^ d := by unfold cRad; linarith only [h₁, h₃]
      _ = (10 : ℝ) ^ (2 * d) := by rw [pow_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hM _
  · have hs' : 1 ≤ Real.sqrt (d : ℝ) :=
      (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith only [hd'])
    have hb : (4 : ℝ) ≤ 30.1 * Real.pi * Real.sqrt d * (↑d + 1) := by
      have hp : 1 ≤ Real.pi := (show (1 : ℝ) ≤ 3 by norm_num).trans Real.pi_gt_three.le
      calc
        (4 : ℝ) ≤ 30.1 := by norm_num
        _ ≤ 30.1 * Real.pi := le_mul_of_one_le_right (by norm_num) hp
        _ ≤ _ := (le_mul_of_one_le_right (by positivity) hs').trans
          (le_mul_of_one_le_right (by positivity) (by linarith only [hd']))
    have hpow : (4 : ℝ) ≤ (30.1 * Real.pi * Real.sqrt d * (↑d + 1)) ^ (d - 1) := by
      rw [← pow_one (4 : ℝ)]
      exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans
        (pow_le_pow_left₀ (by norm_num) hb _)
    have hj : (2 * d : ℕ) < jAttach d := by
      apply Nat.lt_ceil.mpr
      push_cast
      have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * ((d : ℝ) - 1) by
        linarith only [hd'])
      linarith only [h, hd']
    exact pow_lt_pow_right₀ (by linarith only [hM]) hj

/-- Unfold the standing quantifiers using a separation threshold and a base-exponent threshold. -/
theorem forHierarchyScales_of_threshold
    {Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (R : ℝ) (h : ∀ K : DimensionalConstants d, R ≤ K.rSep →
      ∀ α : ℝ, 1 < α → α ≤ d / 2 →
      ∃ m₀ : ℕ, ∀ S : ScaleParameters K α, m₀ ≤ S.mBase → Ψ K α S) :
    ForHierarchyScales d Ψ := by
  unfold ForHierarchyScales EventuallyDim
  refine Eventually.of_forall fun γA => Eventually.of_forall fun cEff => ?_
  filter_upwards [eventually_ge_atTop R] with rSep hrSep
  refine Eventually.of_forall fun cShell => Eventually.of_forall fun cB =>
    Eventually.of_forall fun cCap => Eventually.of_forall fun cDep =>
    Eventually.of_forall fun c0 K _ _ hSep _ _ E _ _ _ α hα hαd => ?_
  obtain ⟨m₀, hm₀⟩ := h K (hSep ▸ hrSep) α hα hαd
  unfold EventuallyScales
  filter_upwards [eventually_ge_atTop m₀] with m hm
  exact Eventually.of_forall fun _ S hS => hm₀ S (hS ▸ hm)

theorem mShifted_eq_exponent {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (i : ℕ) : S.mShifted i = Scales.exponent (K.tau α) S.mBase i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [ScaleParameters.mShifted, Scales.exponent, ih]

theorem hierarchy_tau_pos {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α) :
    0 < K.tau α := by
  have := K.gammaA_pos
  unfold DimensionalConstants.tau
  positivity

/-- The defining maximum exists at every fixed scale. -/
theorem kMax_existsUnique_at_scales (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (s : ℝ) (hs : 0 < s) : ∃! k : ℕ, IsKMax S s k := by
  have hα := S.one_lt_alpha
  have hτ : 0 < K.tau α := hierarchy_tau_pos hα
  have hr : Tendsto (fun i => S.r i) atTop atTop := by
    simp only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent]
    change Tendsto (Scales.radius (K.tau α) S.mBase ∘ (· + 2)) atTop atTop
    exact (Scales.radius_tendsto hτ S.one_le_mBase).comp (tendsto_add_atTop_nat 2)
  have hc := (cRad_lt_mAttach_pow_lt_cAttach hd).1
  have hcut := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.le
    (show (0 : ℝ) ≤ 10 by norm_num)) hs.le
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hr.eventually (eventually_gt_atTop (10 * mAttach d ^ (2 * d) * s)))
  have hb (j : ℕ) (hj : KMaxCondition S s j) : j ≤ N + 9 := by
    by_contra! h
    have hlt := hN (j - 9) (by omega)
    have hpow : 1 ≤ ((3 : ℝ) ^ S.mShifted (j + 1)) ^ (2.1 * K.tau α) :=
      Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
    have hp : 0 ≤ S.r (j - 9) := by unfold ScaleParameters.r; positivity
    exact (hlt.not_ge ((le_mul_of_one_le_left hp hpow).trans (hj.trans hcut)))
  let T : Set ℕ := {j | 9 ≤ j ∧ KMaxCondition S s j}
  by_cases hn : T.Nonempty
  · have hT : BddAbove T := ⟨N + 9, fun j hj => hb j hj.2⟩
    have hm : sSup T ∈ T := Nat.sSup_mem hn hT
    refine ⟨sSup T, Or.inl ⟨hm.1, hm.2, fun j hj hc => le_csSup hT ⟨hj, hc⟩⟩, ?_⟩
    intro j hj
    rcases hj with ⟨hj, hc, hmax⟩ | ⟨_, he⟩
    · exact le_antisymm (le_csSup hT ⟨hj, hc⟩) (hmax _ hm.1 hm.2)
    · exact (he _ hm.1 hm.2).elim
  · have he (j : ℕ) (hj : 9 ≤ j) : ¬ KMaxCondition S s j :=
      fun hc => hn ⟨j, hj, hc⟩
    exact ⟨8, Or.inr ⟨rfl, he⟩, fun j hj =>
      hj.elim (fun h => (he j h.1 h.2.1).elim) And.left⟩

/-- `K_max(s)` exists and is unique (Section 7). -/
theorem kMax_existsUnique (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ s : ℝ, 0 < s → ∃! k : ℕ, IsKMax S s k := by
  apply forHierarchyScales_of_threshold 0
  exact fun _ _ _ _ _ => ⟨0, fun S _ s hs => kMax_existsUnique_at_scales hd S s hs⟩

end IsotropicDrift.Construction

end
