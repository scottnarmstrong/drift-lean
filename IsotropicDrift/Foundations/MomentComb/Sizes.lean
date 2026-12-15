/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsBigOGammaOne
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import IsotropicDrift.Foundations.DriftLimit.MomentCubes
import IsotropicDrift.Foundations.Gamma.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Tail bounds from finitely many normalized tile norms -/

public section

open MeasureTheory Finset IsotropicDrift.DriftLimit
open scoped ENNReal

namespace IsotropicDrift.Foundations.MomentComb

private theorem tile_moment_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (d : ℕ) (hd : 1 ≤ d)
    (T : Finset ι) (X : ι → Ω → ℝ≥0∞) (Y : Ω → ℝ≥0∞) (r l A : ℝ)
    (hr : 0 < r) (hl : 0 < l) (hA : 0 ≤ A)
    (hX : ∀ i ∈ T, Measurable (X i))
    (htail : ∀ i ∈ T, IsBigOGammaOne P (X i) A)
    (hcard : (T.card : ℝ) ≤ (3 * max 1 (l / r)) ^ d)
    (hcover : ∀ ω, Y ω ^ (2 * (d : ℝ)) ≤
      ENNReal.ofReal ((r / l) ^ d) * ∑ i ∈ T, X i ω ^ (2 * (d : ℝ)))
    (p : ℝ) (hp : 2 * (d : ℝ) ≤ p) :
    moment P p Y ≤ ENNReal.ofReal (2 * p * A * (3 * max 1 (r / l)) ^ (1 / 2 : ℝ)) := by
  let D : ℝ := 2 * d
  let c : ℝ := (r / l) ^ d
  let s : ℝ := 3 * max 1 (r / l)
  let B : ℝ := 2 * p * A
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < D := by dsimp only [D]; linarith
  have hpD : 1 ≤ p / D := (one_le_div hD).mpr hp
  have hp' : 1 ≤ p := by linarith
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hmul : r / l * max 1 (l / r) = max 1 (r / l) := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_one,
      show r / l * (l / r) = 1 by field_simp, max_comm]
  have hcT : c * T.card ≤ s ^ d := by
    calc
      _ ≤ c * (3 * max 1 (l / r)) ^ d := mul_le_mul_of_nonneg_left hcard hc
      _ = _ := by
        dsimp only [c, s]
        rw [← mul_pow, ← mul_left_comm, hmul]
  have hpower (V : Ω → ℝ≥0∞) :
      moment P (p / D) (fun ω => V ω ^ D) = moment P p V ^ D := by
    unfold moment
    simp_rw [← ENNReal.rpow_mul]
    rw [show D * (p / D) = p by field_simp, inv_div, div_eq_mul_inv, mul_comm D]
  have hh i (hi : i ∈ T) :
      moment P (p / D) (fun ω => X i ω ^ D) ≤ ENNReal.ofReal B ^ D :=
    (hpower (X i)).le.trans (ENNReal.rpow_le_rpow
      (lintegral_rpow_le_of_tail (hX i hi).aemeasurable hA (htail i hi) hp') hD.le)
  have hcoeff : ENNReal.ofReal c * (T.card : ℝ≥0∞) ≤ ENNReal.ofReal (s ^ d) := by
    rwa [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc, ENNReal.ofReal_le_ofReal_iff
      (pow_nonneg hs _)]
  apply (ENNReal.rpow_le_rpow_iff hD).mp
  rw [← hpower Y]
  calc
    _ ≤ moment P (p / D) (fun ω => ENNReal.ofReal c * ∑ i ∈ T, X i ω ^ D) :=
      moment_mono P (zero_le_one.trans hpD) hcover
    _ = ENNReal.ofReal c * moment P (p / D) (fun ω => ∑ i ∈ T, X i ω ^ D) :=
      moment_mul P (zero_lt_one.trans_le hpD) _ _
        (Finset.measurable_fun_sum T fun i hi => (hX i hi).pow_const _)
    _ ≤ ENNReal.ofReal c * ∑ i ∈ T, ENNReal.ofReal B ^ D :=
      mul_le_mul_of_nonneg_left ((moment_finsetSum_le P hpD T
        (fun i hi => (hX i hi).pow_const D)).trans (sum_le_sum hh)) bot_le
    _ ≤ ENNReal.ofReal (s ^ d) * ENNReal.ofReal B ^ D := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc (ENNReal.ofReal c)]
      exact mul_le_mul_of_nonneg_right hcoeff bot_le
    _ = _ := by
      change _ = ENNReal.ofReal (B * s ^ (1 / 2 : ℝ)) ^ D
      have he : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) ^ D = ENNReal.ofReal (s ^ d) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs (1 / 2 : ℝ)) hD.le,
          ← Real.rpow_mul hs, show (1 / 2 : ℝ) * D = (d : ℝ) by dsimp only [D]; ring,
          Real.rpow_natCast]
      rw [ENNReal.ofReal_mul hB, ENNReal.mul_rpow_of_nonneg _ _ hD.le, he, mul_comm]

/-- The finite tile argument in Section 14 (e.mom.sizes).
`X` gives the normalized norms on the side-`r) tiles and `Y` the normalized
norm on the side-`l` observation cube. The factor in `hcover` is the tile-to-cube
volume ratio, and `hcard` is the grid count. `X₀` is the base norm on the concentric
larger cube, and `Y₀` is the base norm on `4u` multiplied by `r₀`; `hbase`
is the printed restriction factor. The two input tails are from l.drift.
The constant is fixed after `d` and the l.drift constant `Cᵦ(d)`. -/
theorem comparison_sizes (d : ℕ) (hd : 1 ≤ d) (Cᵦ : ℝ) (hCᵦ : 0 < Cᵦ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (T : Finset ι) (r l r₀ η α : ℝ)
      (X : ι → Ω → ℝ≥0∞) (Y X₀ Y₀ : Ω → ℝ≥0∞),
      0 < r → 0 < l → 0 < r₀ → 0 < η →
      (∀ i ∈ T, Measurable (X i)) → AEMeasurable Y P →
      (∀ i ∈ T, IsBigOGammaOne P (X i) (Cᵦ * η * r ^ (-α))) →
      IsBigOGammaOne P X₀ (Cᵦ * η) →
      (T.card : ℝ) ≤ (3 * max 1 (l / r)) ^ d →
      (∀ ω, Y ω ^ (2 * (d : ℝ)) ≤
        ENNReal.ofReal ((r / l) ^ d) * ∑ i ∈ T, X i ω ^ (2 * (d : ℝ))) →
      (∀ ω, Y₀ ω ≤ ENNReal.ofReal (r₀ * (3 / 2)) * X₀ ω) →
      IsBigOGammaOne P Y (C * η * r ^ (-α) * (max 1 (r / l)) ^ (1 / 2 : ℝ)) ∧
        IsBigOGammaOne P Y₀ (C * η * r₀) := by
  let D : ℝ := 2 * d
  let C₁ : ℝ := Real.exp 1 * D * (2 * Cᵦ * (3 : ℝ) ^ (1 / 2 : ℝ))
  let C₀ : ℝ := (3 / 2) * Cᵦ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 1 ≤ D := by dsimp only [D]; linarith
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨max C₁ C₀, hC₀.trans_le (le_max_right _ _), ?_⟩
  intro Ω ι m P prob T r l r₀ η α X Y X₀ Y₀ hr hl hr₀ hη hX hY ht h₀ hc hcov hbase
  let A := Cᵦ * η * r ^ (-α)
  let s : ℝ := (3 * max 1 (r / l)) ^ (1 / 2 : ℝ)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hs : 0 < s := by dsimp only [s]; positivity
  have hYtail : IsBigOGammaOne P Y (Real.exp 1 * D * (2 * A * s)) := by
    apply tail_of_lintegral_rpow_le hY (by positivity) hD
    intro p hp
    rw [show p * (2 * A * s) = 2 * p * A * s by ring]
    exact tile_moment_le P d hd T X Y r l A hr hl hA.le hX ht hc hcov p hp
  constructor
  · intro t ht'
    refine (measure_mono ?_).trans (hYtail t ht')
    intro ω hω
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hω
    rw [show Real.exp 1 * D * (2 * A * s) =
        C₁ * η * r ^ (-α) * (max 1 (r / l)) ^ (1 / 2 : ℝ) by
      dsimp only [A, s, C₁]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity)]
      ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hη.le) (by positivity)) (by positivity))
      (zero_le_one.trans ht')
  · intro t ht'
    refine (measure_mono ?_).trans (h₀ t ht')
    intro ω hω
    have hcoef : (0 : ℝ) ≤ r₀ * (3 / 2) := by positivity
    have hmul : ENNReal.ofReal (r₀ * (3 / 2)) * ENNReal.ofReal (t * (Cᵦ * η)) ≤
        ENNReal.ofReal (t * (max C₁ C₀ * η * r₀)) := by
      rw [← ENNReal.ofReal_mul hcoef, show r₀ * (3 / 2) * (t * (Cᵦ * η)) =
        t * (C₀ * η * r₀) by dsimp only [C₀]; ring]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right _ _) hη.le) hr₀.le) (zero_le_one.trans ht'))
    exact lt_of_not_ge fun hω' => (not_le_of_gt hω)
      ((hbase ω).trans ((mul_le_mul_of_nonneg_left hω' bot_le).trans hmul))

end IsotropicDrift.Foundations.MomentComb

end
