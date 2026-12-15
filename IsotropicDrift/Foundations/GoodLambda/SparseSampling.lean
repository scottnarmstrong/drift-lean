/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import PDEFoundation.Measure.BallMaximalStrongMoment
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Count

/-! # Weighted testing on the disjoint major subsets of a sparse ball family -/

public section

namespace IsotropicDrift.GoodLambda

open MeasureTheory Set PDE
open scoped ENNReal

variable {d : ℕ}

private theorem weighted_sum_holder {ι : Type*} [Fintype ι]
    (w u v : ι → ℝ≥0∞) {p q : ℝ} (hpq : p.HolderConjugate q) :
    (∑ i, w i * u i * v i) ≤
      (∑ i, w i * u i ^ p) ^ (1 / p) * (∑ i, w i * v i ^ q) ^ (1 / q) := by
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let F := fun i => w i ^ (1 / p) * u i
  let G := fun i => w i ^ (1 / q) * v i
  have hf : Measurable F := fun _ _ => trivial
  have hg : Measurable G := fun _ _ => trivial
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hpq hf.aemeasurable hg.aemeasurable
  rw [lintegral_count, lintegral_count, lintegral_count] at h
  simp only [tsum_fintype, Pi.mul_apply] at h
  have hfg (i : ι) : F i * G i = w i * u i * v i := by
    calc
      _ = (w i ^ (1 / p) * w i ^ (1 / q)) * u i * v i := by dsimp [F, G]; ac_rfl
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hpq.one_div_nonneg hpq.symm.one_div_nonneg,
          hpq.one_div_add_one_div, div_one, ENNReal.rpow_one]
  have ha (i : ι) : F i ^ p = w i * u i ^ p := by
    dsimp only [F]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ hpq.ne_zero, ENNReal.rpow_one]
  have hb (i : ι) : G i ^ q = w i * v i ^ q := by
    dsimp only [G]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ hpq.symm.ne_zero, ENNReal.rpow_one]
  simpa only [hfg, ha, hb] using h

private theorem sample_moment {ι : Type*} [Fintype ι]
    (c : ι → Vec d) (r : ι → ℝ) (E : ι → Set (Vec d))
    (hr : ∀ i, 0 < r i) (hEm : ∀ i, MeasurableSet (E i))
    (hE : ∀ i, E i ⊆ eBall (c i) (r i)) (hdis : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hhalf : ∀ i, volume (eBall (c i) (r i)) ≤ 2 * volume (E i))
    {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (g : Vec d → ℝ) (hg : MemLp g (ENNReal.ofReal q) volume) :
    let s := q / p
    (∑ i, volume (eBall (c i) (r i)) * avgLpNorm (ENNReal.ofReal p) (eBall (c i) (r i)) g ^ q) ≤
      (2 * ENNReal.ofReal ((2 : ℝ) ^ s * (3 : ℝ) ^ d * s / (s - 1))) *
        (eLpNorm g (ENNReal.ofReal q) volume) ^ q := by
  classical
  let s := q / p
  let b := fun x => |g x| ^ p
  let M := fun x => uncenteredBallMaximal b x ^ s
  have hq : 0 < q := hp.trans hpq
  have hs : 1 < s := (one_lt_div hp).2 hpq
  have hb : MemLp b (ENNReal.ofReal s) volume := by
    simpa only [b, s, ENNReal.ofReal_div_of_pos hp, ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
      hg.norm_rpow_div (ENNReal.ofReal p)
  have hreal (x : Vec d) : ENNReal.ofReal |b x| = ‖g x‖ₑ ^ p := by
    dsimp only [b]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (g x)) p), Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (g x)) hp.le]
  have hpoint (i : ι) (x : Vec d) (hx : x ∈ E i) :
      avgLpNorm (ENNReal.ofReal p) (eBall (c i) (r i)) g ^ q ≤ M x := by
    rw [avgLpNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      (hg.aestronglyMeasurable.restrict.smul_measure _), ENNReal.toReal_ofReal hp.le,
      lintegral_smul_measure, ← ENNReal.rpow_mul, show 1 / p * q = s by dsimp [s]; ring]
    simp_rw [← hreal, eBall_eq_roundBall _ (hr i)]
    apply ENNReal.rpow_le_rpow _ (zero_lt_one.trans hs).le
    exact lintegralAverage_le_uncenteredBallMaximal b (hr i)
      (eBall_eq_roundBall _ (hr i) ▸ hE i hx)
  have hsum : (∑ i, volume (eBall (c i) (r i)) *
      avgLpNorm (ENNReal.ofReal p) (eBall (c i) (r i)) g ^ q) ≤ 2 * ∫⁻ x, M x := by
    have hwhole : (∫⁻ x in ⋃ i, E i, M x) ≤ ∫⁻ x, M x := setLIntegral_le_lintegral _ _
    refine le_trans ?_ (mul_le_mul_right hwhole _)
    rw [lintegral_iUnion hEm hdis, tsum_fintype, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ (2 * volume (E i)) * avgLpNorm (ENNReal.ofReal p) (eBall (c i) (r i)) g ^ q :=
        mul_le_mul_left (hhalf i) _
      _ = 2 * (∫⁻ _ in E i, avgLpNorm (ENNReal.ofReal p) (eBall (c i) (r i)) g ^ q) := by
        rw [lintegral_const, Measure.restrict_apply_univ, mul_assoc, mul_comm (volume (E i))]
      _ ≤ _ := mul_le_mul_right (setLIntegral_mono' (hEm i) (hpoint i)) _
  have hmoment := lintegral_rpow_uncenteredBallMaximal_le b hs hb
  have hpow : p * s = q := by dsimp [s]; field_simp
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_lt_one.trans hs).le, hreal,
    ← ENNReal.rpow_mul, hpow] at hmoment
  have hnorm : eLpNorm g (ENNReal.ofReal q) volume ^ q = ∫⁻ x, ‖g x‖ₑ ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le,
      ← ENNReal.rpow_mul, div_mul_cancel₀ _ hq.ne', ENNReal.rpow_one]
  dsimp only
  rw [hnorm, mul_assoc]
  exact hsum.trans (mul_le_mul_right hmoment _)

/-- The weighted sequence Hölder estimate used on the right side of the
second inequality in `e.pc.max`, Section 8. -/
theorem sparse_weighted_test_le {ι : Type*} [Fintype ι]
    (c : ι → Vec d) (r : ι → ℝ) (E : ι → Set (Vec d))
    (hr : ∀ i, 0 < r i) (hEm : ∀ i, MeasurableSet (E i))
    (hE : ∀ i, E i ⊆ eBall (c i) (r i)) (hdis : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hhalf : ∀ i, volume (eBall (c i) (r i)) ≤ 2 * volume (E i))
    {p q a : ℝ} (hpq : p.HolderConjugate q) (ha : 0 < a) (haq : a < q)
    (u : ι → ℝ≥0∞) (g : Vec d → ℝ) (hg : MemLp g (ENNReal.ofReal q) volume) :
    let s := q / a
    (∑ i, volume (eBall (c i) (r i)) * u i *
      avgLpNorm (ENNReal.ofReal a) (eBall (c i) (r i)) g) ≤
      (2 * ENNReal.ofReal ((2 : ℝ) ^ s * (3 : ℝ) ^ d * s / (s - 1))) ^ (1 / q) *
        (∑ i, volume (eBall (c i) (r i)) * u i ^ p) ^ (1 / p) *
        eLpNorm g (ENNReal.ofReal q) volume := by
  let s := q / a
  let C := 2 * ENNReal.ofReal ((2 : ℝ) ^ s * (3 : ℝ) ^ d * s / (s - 1))
  have hsum := sample_moment c r E hr hEm hE hdis hhalf ha haq g hg
  refine (weighted_sum_holder (fun i => volume (eBall (c i) (r i))) u
    (fun i => avgLpNorm (ENNReal.ofReal a) (eBall (c i) (r i)) g) hpq).trans ?_
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow hsum hpq.symm.one_div_nonneg) _).trans_eq ?_
  change _ * (C * (eLpNorm g (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) = _
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.one_div_nonneg, ← ENNReal.rpow_mul,
    show q * (1 / q) = 1 by field_simp [hpq.symm.ne_zero], ENNReal.rpow_one]
  dsimp only [C, s]
  ac_rfl

end IsotropicDrift.GoodLambda
