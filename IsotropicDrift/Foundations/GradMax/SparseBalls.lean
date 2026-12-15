/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.EuclideanBall.Topology
import PDEFoundation.Measure.BallMaximal
import PDEFoundation.Measure.BallMaximalStrongMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Sampling normalized norms on balls with disjoint major subsets -/

public section

namespace IsotropicDrift.GradMax

open PDE MeasureTheory Set
open scoped ENNReal

/-- First inequality of `e.pc.max`, Section 8.
Each ball has a disjoint measurable subset of at least half its volume. -/
theorem sparseBall_avgLpNorm {d : ℕ} (s : ℝ) (hs : 1 < s) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (p q : ℝ), 1 ≤ p → q / p = s →
    ∀ {ι : Type} [Fintype ι] (c : ι → Vec d) (r : ι → ℝ) (E : ι → Set (Vec d))
      (f : Vec d → ℝ), (∀ i, 0 < r i) →
      (∀ i, MeasurableSet (E i)) → (∀ i, E i ⊆ euclideanBall (c i) (r i)) →
      Pairwise (fun i j => Disjoint (E i) (E j)) →
      (∀ i, volume (euclideanBall (c i) (r i)) ≤ 2 * volume (E i)) →
      MemLp f (ENNReal.ofReal q) volume →
      (∑ i, volume (euclideanBall (c i) (r i)) *
        avgLpNorm (ENNReal.ofReal p) (euclideanBall (c i) (r i)) f ^ q) ^ (1 / q)
        ≤ C * eLpNorm f (ENNReal.ofReal q) volume := by
  classical
  let K := ENNReal.ofReal ((2 : ℝ) ^ s * 3 ^ d * s / (s - 1))
  refine ⟨max 1 (2 * K), max_lt (by norm_num)
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)), ?_⟩
  intro p q hp hratio
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hs' : 1 < q / p := hratio ▸ hs
  have hpq : p < q := (one_lt_div hp0).1 hs'
  have hq0 : 0 < q := hp0.trans hpq
  have hpq' : p * (q / p) = q := by field_simp
  have hqE : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hpE : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hqN : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hpN : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  intro ι _ c r E f hr hEm hEB hdis hhalf hf
  let g : Vec d → ℝ := fun x => |f x| ^ p
  have hgabs (x : Vec d) : ENNReal.ofReal |g x| = ‖f x‖ₑ ^ p := by
    rw [Real.enorm_eq_ofReal_abs]
    exact (congrArg ENNReal.ofReal (abs_of_nonneg
      (Real.rpow_nonneg (abs_nonneg (f x)) p))).trans
      (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hp0.le).symm
  have hgm : AEStronglyMeasurable g volume :=
    (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable (continuous_abs.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  have hgpow (x : Vec d) : ‖g x‖ₑ ^ (q / p) = ‖f x‖ₑ ^ q := by
    rw [Real.enorm_eq_ofReal_abs, hgabs, ← ENNReal.rpow_mul, hpq']
  have hqint : (∫⁻ x, ‖f x‖ₑ ^ q) < ∞ := by
    simpa only [hqE] using (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hqN
      ENNReal.ofReal_ne_top hf.eLpNorm_lt_top)
  have hg : MemLp g (ENNReal.ofReal (q / p)) volume := by
    rw [memLp_iff]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr
      (zero_lt_one.trans hs')).ne' ENNReal.ofReal_ne_top hgm,
      ENNReal.toReal_ofReal (zero_lt_one.trans hs').le]
    simp_rw [hgpow]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hqint.ne
  let M : Vec d → ℝ≥0∞ := fun x => uncenteredBallMaximal g x ^ (q / p)
  have hpoint (i : ι) (x : Vec d) (hx : x ∈ E i) :
      avgLpNorm (ENNReal.ofReal p) (euclideanBall (c i) (r i)) f ^ q ≤ M x := by
    rw [avgLpNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal hpN ENNReal.ofReal_ne_top
      (hf.aestronglyMeasurable.restrict.smul_measure _), hpE, lintegral_smul_measure, ← ENNReal.rpow_mul]
    rw [show 1 / p * q = q / p by ring]
    simp_rw [← hgabs]
    exact ENNReal.rpow_le_rpow
      (lintegralAverage_le_uncenteredBallMaximal g (hr i) (hEB i hx)) (by positivity)
  have hsum : (∑ i, volume (euclideanBall (c i) (r i)) *
        avgLpNorm (ENNReal.ofReal p) (euclideanBall (c i) (r i)) f ^ q) ≤
        2 * ∫⁻ x, M x := by
    have hU : (∫⁻ x in ⋃ i, E i, M x) ≤ ∫⁻ x, M x :=
      setLIntegral_le_lintegral _ _
    refine le_trans ?_ (mul_le_mul_right hU _)
    rw [lintegral_iUnion hEm hdis, tsum_fintype, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let v := avgLpNorm (ENNReal.ofReal p) (euclideanBall (c i) (r i)) f ^ q
    calc
      volume (euclideanBall (c i) (r i)) * v ≤ (2 * volume (E i)) * v :=
        mul_le_mul_left (hhalf i) _
      _ = 2 * (∫⁻ _ in E i, v) := by rw [lintegral_const, Measure.restrict_apply_univ,
        mul_assoc, mul_comm (volume (E i))]
      _ ≤ 2 * ∫⁻ x in E i, M x :=
        mul_le_mul_right (setLIntegral_mono' (hEm i) (hpoint i)) _
  have hmoment : (∫⁻ x, M x) ≤ K * ∫⁻ x, ‖f x‖ₑ ^ q := by
    have h := lintegral_rpow_uncenteredBallMaximal_le g hs' hg
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_lt_one.trans hs').le,
      hgabs, ← ENNReal.rpow_mul, hpq'] at h
    simpa only [M, hratio] using h
  have hroot : 0 ≤ 1 / q := by positivity
  have hconstant : (2 * K) ^ (1 / q) ≤ max 1 (2 * K) := by
    have hq1 : 1 ≤ q := hp.trans hpq.le
    calc
      (2 * K) ^ (1 / q) ≤ (max 1 (2 * K)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (le_max_right _ _) hroot
      _ ≤ (max 1 (2 * K)) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (le_max_left _ _) ((div_le_one hq0).2 hq1)
      _ = max 1 (2 * K) := ENNReal.rpow_one _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hqN ENNReal.ofReal_ne_top hf.aestronglyMeasurable, hqE]
  calc
    _ ≤ (2 * (K * ∫⁻ x, ‖f x‖ₑ ^ q)) ^ (1 / q) :=
      ENNReal.rpow_le_rpow (hsum.trans (mul_le_mul_right hmoment _)) hroot
    _ = (2 * K) ^ (1 / q) * (∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q) := by
      rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hroot]
    _ ≤ _ := mul_le_mul_left hconstant _

end IsotropicDrift.GradMax
