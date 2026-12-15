/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Failure probabilities for the cover events

The two union bounds for clause (a) and the combination of (a), (b), and (c)
in Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

open MeasureTheory Finset
open scoped ENNReal

private theorem absorb_power {a c x : ℝ} (hc : 0 < c) :
    a * x - c * x ^ 2 ≤ a ^ 2 / (2 * c) - (c / 2) * x ^ 2 := by
  have h : 0 < 2 * c := by positivity
  have hh : a * x - (c / 2) * x ^ 2 ≤ a ^ 2 / (2 * c) := by
    apply (le_div_iff₀ h).2
    nlinarith only [sq_nonneg (a - c * x)]
  linarith only [hh]

private theorem exp_polynomial_gaussian {a c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    D ^ a * Real.exp (-c * Real.log D ^ 2) ≤
      Real.exp (a ^ 2 / (2 * c)) * Real.exp (-(c / 2) * Real.log D ^ 2) := by
  rw [Real.rpow_def_of_pos hD, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [mul_comm (Real.log D)]
  simpa only [sub_eq_add_neg, neg_mul] using (absorb_power (a := a) (x := Real.log D) hc)

/-- Clause (a) in Section 15. G indexes the lattice point and date
pairs, with H5 at Section 3. B indexes the tested level cubes,
with the tail of the normalized increment at Section 6.
The lower exponent bound on the dates is from Appendix A
as applied in Section 15. Missing cubes or levels can be omitted. -/
theorem measure_cover_good_fail {d : ℕ} :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        (D : ℝ), Real.exp 1 ≤ D →
        ∀ (s : Finset ι) (t : ℕ → Finset κ) (G : ι → Set Ω) (B : ℕ → κ → Set Ω)
          (m : ι → ℕ),
          (s.card : ℝ) ≤ 10 * (8 * D + 1) ^ d →
          (∀ i ∈ s, Real.log D / (2 * Real.log 3) ≤ (m i : ℝ)) →
          (∀ i ∈ s, P (G i) ≤ ENNReal.ofReal (Real.exp (-(m i : ℝ)^2))) →
          (∀ l, ((t l).card : ℝ) ≤ (4 * D) ^ d) →
          (∀ l i, i ∈ t l → P (B l i) ≤
            ENNReal.ofReal (Real.exp (-((l : ℝ) + 1) * (Real.log D)^2))) →
          P ((⋃ i ∈ s, G i) ∪ ⋃ l, ⋃ i ∈ t l, B l i) ≤
            ENNReal.ofReal (C * Real.exp (-c * (Real.log D)^2)) := by
  let a : ℝ := (2 * Real.log 3)⁻¹ ^ 2
  have hlog₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ha : 0 < a := by positivity
  let c := min (a / 2) (1 / 2)
  let C₁ := 10 * (9 : ℝ) ^ d * Real.exp ((d : ℝ)^2 / (2 * a))
  let C₂ := (4 : ℝ) ^ d / (1 - Real.exp (-1)) * Real.exp ((d : ℝ)^2 / 2)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have he := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)
  have hCe : 0 < 1 - Real.exp (-1) := sub_pos.mpr he
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨C₁ + C₂, c, add_pos hC₁ hC₂, hc, ?_⟩
  intro Ω ι κ _ P D hD s t G B m hcount hm hG ht hB
  have hD₁ : 1 ≤ D := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hD
  have hDp : 0 < D := zero_lt_one.trans_le hD₁
  have hlog : 1 ≤ Real.log D := Real.le_log_iff_exp_le hDp |>.2 hD
  let u := Real.exp (-(Real.log D)^2)
  have hu₀ : 0 ≤ u := Real.exp_nonneg _
  have hu : u ≤ Real.exp (-1) := Real.exp_le_exp.mpr <| neg_le_neg (by
    simpa using pow_le_pow_left₀ zero_le_one hlog 2)
  have hfG : P (⋃ i ∈ s, G i) ≤ ENNReal.ofReal (C₁ * Real.exp (-c * (Real.log D)^2)) := by
    have hGs i (hi : i ∈ s) : P (G i) ≤ ENNReal.ofReal (Real.exp (-a * (Real.log D)^2)) := by
      apply (hG i hi).trans
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h1 := pow_le_pow_left₀
        (div_nonneg (Real.log_nonneg hD₁) (by positivity)) (hm i hi) 2
      rw [div_eq_mul_inv, mul_pow] at h1
      dsimp only [a]
      rw [neg_mul, mul_comm ((2 * Real.log 3)⁻¹ ^ 2)]
      exact neg_le_neg h1
    calc
      _ ≤ ∑ i ∈ s, P (G i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ s, ENNReal.ofReal (Real.exp (-a * (Real.log D)^2)) :=
        sum_le_sum hGs
      _ = ENNReal.ofReal ((s.card : ℝ) * Real.exp (-a * (Real.log D)^2)) := by
        rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hcount' : (s.card : ℝ) ≤ 10 * (9 * D)^d := hcount.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (show 8 * D + 1 ≤ 9 * D by linarith only [hD₁]) _) (by norm_num))
        refine (mul_le_mul_of_nonneg_right hcount' (Real.exp_nonneg _)).trans ?_
        rw [mul_pow, ← Real.rpow_natCast (x := D)]
        calc
          _ = (10 * (9 : ℝ)^d) * (D ^ (d : ℝ) * Real.exp (-a * (Real.log D)^2)) := by ring
          _ ≤ (10 * (9 : ℝ)^d) * (Real.exp ((d : ℝ)^2 / (2 * a)) *
              Real.exp (-(a / 2) * (Real.log D)^2)) :=
            mul_le_mul_of_nonneg_left (exp_polynomial_gaussian ha hDp) (by positivity)
          _ ≤ _ := by
            dsimp only [C₁]
            rw [← mul_assoc]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (neg_le_neg (min_le_left _ _)) (sq_nonneg _))
  have hfB : P (⋃ l, ⋃ i ∈ t l, B l i) ≤ ENNReal.ofReal (C₂ * Real.exp (-c * (Real.log D)^2)) := by
    have hlevel l : P (⋃ i ∈ t l, B l i) ≤ ENNReal.ofReal ((4 * D)^d * u * u ^ l) := by
      have heq : Real.exp (-((l : ℝ) + 1) * (Real.log D)^2) = u * u ^ l := by
        dsimp [u]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      calc
        _ ≤ ∑ i ∈ t l, P (B l i) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _i ∈ t l, ENNReal.ofReal (u * u ^ l) :=
          sum_le_sum (fun i hi => (hB l i hi).trans_eq (congrArg ENNReal.ofReal heq))
        _ = ENNReal.ofReal (((t l).card : ℝ) * (u * u ^ l)) := by
          rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ _ := by
          rw [mul_assoc]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (ht l) (by positivity))
    have hg := (hasSum_geometric_of_lt_one hu₀ (hu.trans_lt he)).mul_left ((4 * D)^d * u)
    calc
      _ ≤ ∑' l, P (⋃ i ∈ t l, B l i) := measure_iUnion_le _
      _ ≤ ∑' l, ENNReal.ofReal ((4 * D)^d * u * u ^ l) := ENNReal.tsum_le_tsum hlevel
      _ = ENNReal.ofReal (((4 * D)^d * u) / (1 - u)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) hg.summable, hg.tsum_eq, div_eq_mul_inv]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hh := div_le_div_of_nonneg_left (show 0 ≤ (4 * D)^d * u by positivity)
          hCe (sub_le_sub_left hu _)
        refine hh.trans ?_
        rw [mul_pow, ← Real.rpow_natCast (x := D), mul_assoc, mul_div_right_comm]
        dsimp only [C₂]
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ Real.exp ((d : ℝ)^2 / 2) * Real.exp (-(1 / 2 : ℝ) * (Real.log D)^2) := by
            simpa only [u, neg_one_mul, mul_one] using
              exp_polynomial_gaussian (a := d) (c := 1) (by norm_num) hDp
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (neg_le_neg (min_le_right _ _)) (sq_nonneg _))) (Real.exp_nonneg _)
  refine (measure_union_le _ _).trans ((add_le_add hfG hfB).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

/-- The two bounds before dyadic summation in Section 15.
G is the failure of (a), M and M₀ the failures of (b) for the logarithmic
threshold and zero, and T the failure of (c). -/
theorem measure_cover_failures {d : ℕ} (C₁ c₁ C₂ C₃ : ℝ)
    (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (D : ℝ), Real.exp 1 ≤ D →
        ∀ G M M₀ T : Set Ω,
          P G ≤ ENNReal.ofReal (C₁ * Real.exp (-c₁ * (Real.log D)^2)) →
          P M ≤ ENNReal.ofReal ((4 : ℝ)^d * Real.exp (-(Real.log D)^3)) →
          P M₀ ≤ ENNReal.ofReal (C₂ * D ^ (-(99999 * d : ℝ))) →
          P T ≤ ENNReal.ofReal (C₃ * D ^ (-(11999 * d : ℝ))) →
          P (G ∪ M) ≤ ENNReal.ofReal (C * Real.exp (-c * (Real.log D)^2)) ∧
          P (G ∪ M₀ ∪ T) ≤ ENNReal.ofReal (C * D ^ (-(11999 * d : ℝ))) := by
  let s : ℝ := 11999 * d
  let c := min c₁ 1
  let Cg := C₁ + (4 : ℝ)^d
  let Cp := C₁ * Real.exp (s ^ 2 / (4 * c₁)) + C₂ + C₃
  let C := max Cg Cp
  have hCg : 0 < Cg := add_pos_of_pos_of_nonneg hC₁ (by positivity)
  refine ⟨C, c, hCg.trans_le (le_max_left _ _), lt_min hc₁ zero_lt_one, ?_⟩
  intro Ω _ P D hD G M M₀ T hG hM hM₀ hT
  have hD₁ : 1 ≤ D := (Real.one_le_exp zero_le_one).trans hD
  have hDp : 0 < D := zero_lt_one.trans_le hD₁
  have hlog : 1 ≤ Real.log D := (Real.le_log_iff_exp_le hDp).2 hD
  have hgauss : Real.exp (-c₁ * (Real.log D)^2) ≤ Real.exp (-c * (Real.log D)^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _))
  have hmark : Real.exp (-(Real.log D)^3) ≤ Real.exp (-c * (Real.log D)^2) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right ((min_le_right c₁ 1).trans hlog) (sq_nonneg (Real.log D))
    nlinarith only [h]
  have hpoly : Real.exp (-c₁ * (Real.log D)^2) ≤ Real.exp (s ^ 2 / (4 * c₁)) * D ^ (-s) := by
    rw [Real.rpow_def_of_pos hDp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₄ : 0 < 4 * c₁ := by positivity
    have h : s * Real.log D - c₁ * (Real.log D)^2 ≤ s ^ 2 / (4 * c₁) := by
      apply (le_div_iff₀ h₄).2
      nlinarith only [sq_nonneg (s - 2 * c₁ * Real.log D)]
    linarith only [h]
  have hc' : Cg ≤ C := le_max_left _ _
  have hp' : Cp ≤ C := le_max_right _ _
  constructor
  · refine (measure_union_le _ _).trans ((add_le_add hG hM).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (add_le_add (mul_le_mul_of_nonneg_left hgauss hC₁.le)
      (mul_le_mul_of_nonneg_left hmark (by positivity))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hc' (Real.exp_nonneg _)
  · refine ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hG hM₀) hT).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh : D ^ (-(99999 * d : ℝ)) ≤ D ^ (-s) := by
      apply Real.rpow_le_rpow_of_exponent_le hD₁
      dsimp [s]
      have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith only [hd']
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hpoly hC₁.le)
      (mul_le_mul_of_nonneg_left hh hC₂)) le_rfl).trans ?_
    rw [← mul_assoc, ← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right hp' (Real.rpow_nonneg hDp.le _)

end IsotropicDrift.CoverProb
