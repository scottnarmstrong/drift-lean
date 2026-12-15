/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.Hierarchy.Window
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Foundations.Scales.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform counting and the sum of radii in one cube
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem cSharp_le_one (hSep : 0 ≤ K.rSep) : K.cSharp α ≤ 1 := by
  have hx : 3 ≤ 30 * (2 * K.cShell + 4 * K.rSep + 4) := by
    linarith only [hSep, K.two_le_cShell]
  have hlog : 1 ≤ Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [hx])).2
      (by rwa [Real.rpow_one])
  have hden := mul_le_mul (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 3 ^ d) hlog
    zero_le_one (by positivity : (0 : ℝ) ≤ 3 ^ d)
  unfold DimensionalConstants.cSharp
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)).2
  norm_num at hden ⊢
  linarith only [hden, hierarchy_tau_le (K := K) (α := α)]

/-- The generation count prefactor is absorbed by an arbitrarily small positive power
of the scale nine generations earlier. -/
theorem hierarchy_count_threshold (hSep : 0 ≤ K.rSep) (hα : 1 < α)
    (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → ∀ k : ℕ, 9 ≤ k →
      C * (20 + (S.capN (k + 3) : ℝ)) ≤ S.r (k - 9) ^ ε := by
  have hτ : 0 < K.tau α := hierarchy_tau_pos hα
  have hτ' : K.tau α ≤ 1 / 128 := hierarchy_tau_le
  let C₀ := max 1 (3 * C)
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  obtain ⟨N, hN⟩ := Scales.entrance_b _ hτ hτ' C₀ ε hC₀ hε hε'
  refine ⟨max 40 N, ?_⟩
  intro S hS k hk
  have h40 := (le_max_left 40 N).trans hS
  let i := k - 9 + 2
  have hi : k + 3 + 1 + 2 = i + 13 := by dsimp [i]; omega
  have hbound := (Scales.entrance_a (m₀ := S.mBase) hτ hτ' h40).2.2 (i + 12) (i + 10)
    (by omega) (by omega)
  have hm : (40 : ℝ) ≤ Scales.exponent (K.tau α) S.mBase (i + 10) := by
    exact_mod_cast h40.trans ((Nat.le_add_right _ _).trans
      (Scales.base_add_le_exponent hτ S.one_le_mBase _))
  have hcap : (S.capN (k + 3) : ℝ) ≤
      (Scales.exponent (K.tau α) S.mBase (i + 13) : ℝ) := by
    exact_mod_cast (show S.capN (k + 3) ≤ _ from by
      rw [ScaleParameters.capN, ScaleParameters.m, mShifted_eq_exponent, hi]
      apply Nat.ceil_le.mpr
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (cSharp_le_one hSep))
  have hcap' : 20 + (S.capN (k + 3) : ℝ) ≤
      3 * Scales.exponent (K.tau α) S.mBase (i + 10) := by
    rw [show i + 12 + 1 = i + 13 by omega] at hbound
    linarith only [hcap, hbound, hm]
  have hb : (1 : ℝ) ≤ (2 : ℝ) ^ (C₀ * ((i : ℝ) + 8) ^ 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  simp only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent]
  change _ ≤ Scales.radius (K.tau α) S.mBase i ^ ε
  calc
    _ ≤ C * (3 * Scales.exponent (K.tau α) S.mBase (i + 10)) :=
      mul_le_mul_of_nonneg_left hcap' hC
    _ = (3 * C) * Scales.exponent (K.tau α) S.mBase (i + 10) := by ring
    _ ≤ C₀ * (2 : ℝ) ^ (C₀ * ((i : ℝ) + 8) ^ 2) *
        (Scales.exponent (K.tau α) S.mBase (i + 10) : ℝ) ^ C₀ :=
      mul_le_mul ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hb))
        (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
          (show 1 ≤ (Scales.exponent (K.tau α) S.mBase (i + 10) : ℝ) by
            linarith only [hm]) hC₀))
        (Nat.cast_nonneg _) (by positivity)
    _ ≤ _ := (hN S.mBase ((le_max_right _ _).trans hS) i).1

/-- A uniform base threshold for the sum of radii in a scale cube. -/
theorem hierarchy_radius_sum_threshold (hSep : 0 ≤ K.rSep) (hα : 1 < α) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ (k : ℕ) (y : PDE.Vec d),
      ∃ F : Finset (Label d),
        (↑F : Set (Label d)) = {β ∈ H | β.generation = k ∧ β.center ∈ cube y (S.r k)} ∧
        ∑ β ∈ F, 2 * (cRad d * β.radius) ≤
          S.r k * ((3 : ℝ) ^ S.mShifted (k + 1)) ^ (-(2 * K.tau α)) := by
  classical
  have hτ : 0 < K.tau α := hierarchy_tau_pos hα
  obtain ⟨N, hN⟩ := hierarchy_count_threshold (K := K) hSep hα
    (2 * 10 ^ d) (by positivity) (K.tau α / 4) (by positivity)
    (by linarith only [hierarchy_tau_le (K := K) (α := α)])
  refine ⟨N, ?_⟩
  intro S hS n H hH k y
  let T : Set (Label d) := {β ∈ H | β.generation = k ∧ β.center ∈ cube y (S.r k)}
  have hT : T.encard ≤ ((10 ^ d * (20 + S.capN (k + 3)) : ℕ) : ℕ∞) := hH.2.2.2 k y
  have hfin := Set.finite_of_encard_le_coe hT
  let F := hfin.toFinset
  have hF : (↑F : Set (Label d)) = T := hfin.coe_toFinset
  refine ⟨F, hF, ?_⟩
  have hr (j : ℕ) : 0 < S.r j := by unfold ScaleParameters.r; positivity
  by_cases he : F.Nonempty
  · obtain ⟨b, hb⟩ := he
    have hm (β : Label d) (hβ : β ∈ F) :
        β ∈ H ∧ β.generation = k ∧ β.center ∈ cube y (S.r k) := by
      change β ∈ (F : Set (Label d)) at hβ
      rwa [hF] at hβ
    have hk : 9 ≤ k := (hm b hb).2.1 ▸ (hH.1.1 b (hm b hb).1).2.1
    have hprev : k - 1 + 2 = k + 1 := by omega
    have heq : S.r (k - 1) = (3 : ℝ) ^ S.mShifted (k + 1) := by
      rw [ScaleParameters.r, ScaleParameters.m, hprev]
    rw [← heq]
    let u := S.r (k - 1)
    have hscale : S.r (k - 9) ≤ u := by
      simp only [u, ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent]
      exact pow_le_pow_right₀ (by norm_num)
        ((Scales.exponent_strictMono hτ S.one_le_mBase).monotone (by omega))
    have hcard : F.card ≤ 10 ^ d * (20 + S.capN (k + 3)) := by
      rw [hfin.encard_eq_coe_toFinset_card] at hT
      exact_mod_cast hT
    have hcard' : (F.card : ℝ) ≤ 10 ^ d * (20 + (S.capN (k + 3) : ℝ)) := by
      exact_mod_cast hcard
    have hcount : 2 * (F.card : ℝ) ≤ u ^ (K.tau α / 4) := calc
      _ ≤ 2 * (10 ^ d * (20 + (S.capN (k + 3) : ℝ))) :=
        mul_le_mul_of_nonneg_left hcard' (by norm_num)
      _ = 2 * 10 ^ d * (20 + (S.capN (k + 3) : ℝ)) := by ring
      _ ≤ _ := (hN S hS k hk).trans (Real.rpow_le_rpow (hr _).le hscale (by positivity))
    calc
      _ ≤ ∑ _β ∈ F, 2 * (u ^ (-(2.25 * K.tau α)) * S.r k) := by
        apply Finset.sum_le_sum
        intro β hβ
        have hw := (hH.2.2.1 β (hm β hβ).1).2
        rw [(hm β hβ).2.1] at hw
        exact mul_le_mul_of_nonneg_left hw (by norm_num)
      _ = (2 * (F.card : ℝ)) * u ^ (-(2.25 * K.tau α)) * S.r k := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ u ^ (K.tau α / 4) * u ^ (-(2.25 * K.tau α)) * S.r k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount
          (Real.rpow_nonneg (hr _).le _)) (hr _).le
      _ = _ := by
        rw [← Real.rpow_add (hr (k - 1)), show K.tau α / 4 + -(2.25 * K.tau α) =
          -(2 * K.tau α) by ring, mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    exact mul_nonneg (hr k).le (Real.rpow_nonneg (by positivity) _)

/-- **`l.hierarchy`(b)** (Section 7). `r_{k-1} = 3^{m_{k-1}}` with `m_{k-1} = mShifted (k+1)`; the
sum is over the (finite) set of labels of generation `k` centered in `y + r_k □₀`. -/
theorem hierarchy_radius_sum (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ (k : ℕ) (y : PDE.Vec d),
      ∃ F : Finset (Label d),
        (↑F : Set (Label d)) = {β ∈ H | β.generation = k ∧ β.center ∈ cube y (S.r k)} ∧
        ∑ β ∈ F, 2 * (cRad d * β.radius) ≤
          S.r k * ((3 : ℝ) ^ S.mShifted (k + 1)) ^ (-(2 * K.tau α)) := by
  apply forHierarchyScales_of_threshold (d : ℝ)
  intro K hSep α hα _
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact hierarchy_radius_sum_threshold (by linarith only [hSep, hd']) hα

end IsotropicDrift.Construction

end
