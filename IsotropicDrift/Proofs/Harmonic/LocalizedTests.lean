/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.Sobolev
public import IsotropicDrift.Proofs.Harmonic.Tests
import IsotropicDrift.Foundations.Flattening.Scalar
import PDEFoundation.Analysis.Inequalities.Trudinger.CenteredMaximal
import PDEFoundation.Measure.BallMaximalStrongNorm
import PDEFoundation.Sobolev.W1p.EuclideanGradient
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Localized test-gradient bounds

The critical Sobolev bound survives scalar flattening by the maximal
theorem. Restriction to a set of small volume gives the power 1/d in
Section 8.
-/

public section

open PDE PDE.Trudinger MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace IsotropicDrift.Construction

open Foundations.Flattening Foundations.NeumannForms

variable {d : ℕ}

private theorem sobolevTwoStar_gt_two (hd : 3 ≤ d) : (2 : ℝ) < sobolevTwoStar d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (2 : ℝ≥0) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  rw [sobolevTwoStar, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
    NNReal.coe_sub he, NNReal.coe_ofNat]
  change (2 : ℝ) < (2 * (d : ℝ)) / ((d : ℝ) - 2)
  exact (lt_div_iff₀ (by linarith only [hd'])).mpr (by linarith)

private theorem test_restrict_factor (hd : 3 ≤ d) :
    1 / (2 : ℝ≥0∞).toReal - 1 / (sobolevTwoStar d : ℝ≥0∞).toReal = 1 / (d : ℝ) := by
  rw [ENNReal.toReal_ofNat, ENNReal.coe_toReal, one_div, one_div,
    inv_sobolevTwoStar hd, NNReal.coe_inv, NNReal.coe_ofNat]
  ring

private theorem restrict_test_high_norm (hd : 3 ≤ d) {f : Vec d → ℝ}
    {μ : Measure (Vec d)} (hf : AEStronglyMeasurable f μ) (S : Set (Vec d)) :
    eLpNorm f 2 (μ.restrict S) ≤
      eLpNorm f (sobolevTwoStar d) μ * (μ S) ^ (1 / (d : ℝ)) := by
  have hq : (2 : ℝ≥0∞) ≤ sobolevTwoStar d := by
    exact_mod_cast (sobolevTwoStar_gt_two hd).le
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := f) hq
    (hf.restrict (s := S))).trans ?_
  rw [Measure.restrict_apply_univ, test_restrict_factor hd]
  gcongr
  exact Measure.restrict_le_self

/-- On every subset of the working domain the ordinary and flattened
test gradients have a localized L² estimate from the Laplacian. -/
theorem exists_localized_laplacian_test_bounds (hd : 3 ≤ d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {ι : Type*} [Fintype ι] {Ω : Set (Vec d)}
      (hΩ : IsOpen Ω) (A : SamplingFamily d ι Ω 4.5)
      (x : Vec d) (r : ℝ) (φ : testSpace x r) (hsub : euclideanBall x r ⊆ Ω)
      (S : Set (Vec d)), MeasurableSet S → S ⊆ Ω →
      let v := (H10Function.ofContDiff hΩ φ.2.1.smooth φ.2.1.compact (φ.2.2.trans hsub)).toH1Function
      let F := (A.flatH1 hΩ v).grad
      let D := fun y => vecEuclideanNorm (classicalGradient φ.1 y)
      eLpNorm D 2 (volumeOn S) ≤ C * ENNReal.ofReal ‖lapLp x r φ‖ * (volume S) ^ (1 / (d : ℝ)) ∧
        eLpNorm (fun y => vecEuclideanNorm (F y)) 2 (volumeOn S) ≤
          C * ENNReal.ofReal ‖lapLp x r φ‖ * (volume S) ^ (1 / (d : ℝ)) := by
  obtain ⟨Cflat, _, hflatten⟩ := flattening_i d hd 4.5
  let q : ℝ := sobolevTwoStar d
  let CM : ℝ := 2 * (((3 : ℝ) ^ d * q / (q - 1)) ^ (1 / q))
  let CS : ℝ≥0∞ := (d : ℝ≥0∞) * ((d : ℝ≥0∞) * eLpNormLESNormFDerivOfEqInnerConst
    (volume : Measure (Vec d)) (2 : ℝ≥0))
  let C := (max 1 (ENNReal.ofReal Cflat * ENNReal.ofReal CM)) * CS
  have hCS : CS ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top d)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) ENNReal.coe_ne_top)
  have hC : C ≠ ∞ :=
    ENNReal.mul_ne_top (max_lt (by simp) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top)).ne hCS
  refine ⟨C, hC, ?_⟩
  intro ι _ Ω hΩ A x r φ hsub S hS hSΩ
  dsimp only
  let v := (H10Function.ofContDiff hΩ φ.2.1.smooth φ.2.1.compact (φ.2.2.trans hsub)).toH1Function
  let F := (A.flatH1 hΩ v).grad
  let D := fun y => vecEuclideanNorm (classicalGradient φ.1 y)
  let L := ENNReal.ofReal ‖lapLp x r φ‖
  have hq : 1 < q := lt_trans (by norm_num) (sobolevTwoStar_gt_two hd)
  have he : ENNReal.ofReal q = sobolevTwoStar d := ENNReal.ofReal_coe_nnreal
  have hDc : Continuous D :=
    continuous_vecEuclideanNorm.comp (continuous_pi fun i => (φ.2.1.pd i).smooth.continuous)
  have hDzero (y : Vec d) (hy : y ∉ Ω) : D y = 0 := by
    have hz : y ∉ tsupport φ.1 := fun hz => hy (hsub (φ.2.2 hz))
    change vecEuclideanNorm (fun i => (fderiv ℝ φ.1 y) (basisVec i)) = 0
    rw [fderiv_of_notMem_tsupport ℝ hz]
    exact vecEuclideanNorm_eq_zero_iff.mpr rfl
  have hDind : Ω.indicator D = D := by
    ext y
    by_cases h : y ∈ Ω
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, hDzero y h]
  have hD := eLpNorm_test_gradient_twoStar_le hd φ
  have hDm : MemLp D (ENNReal.ofReal q) volume := by
    rw [memLp_iff, he]
    exact hD.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCS.lt_top)
  have hmax := eLpNorm_uncenteredBallMaximal_le D hq hDm
  rw [he] at hmax
  have hSμ : (volumeOn Ω).restrict S = volumeOn S := by
    rw [volumeOn, Measure.restrict_restrict hS, inter_eq_left.mpr hSΩ]
  have hFm : MemLp (fun y => vecEuclideanNorm (F y)) 2 (volumeOn Ω) := by
    simpa only [toHilbertVecField, HilbertVec.norm_eq_vecEuclideanNorm,
      HilbertVec.toVec_toHilbertVec] using
      (gradMemLpOn_iff_memLp_toHilbertVecField.mp (A.flatH1 hΩ v).gradMemL2).norm
  have hF := (hflatten hΩ A v).2.2.2
  have hF' : ∀ᵐ y ∂volumeOn Ω, ‖vecEuclideanNorm (F y)‖ₑ ≤
      ENNReal.ofReal Cflat * ‖uncenteredBallMaximal D y‖ₑ := by
    change ∀ᵐ y ∂volumeOn Ω, ENNReal.ofReal (vecEuclideanNorm (F y)) ≤ _ at hF
    filter_upwards [hF] with y hy
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _), enorm_eq_self]
    refine hy.trans (mul_le_mul_right ?_ _)
    change centeredBallMaximal (Ω.indicator D) y ≤ _
    rw [hDind]
    exact centeredBallMaximal_le_uncentered _ _
  have hFhigh := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (sobolevTwoStar d)
    hFm.aestronglyMeasurable hF'
  have hFn : eLpNorm (fun y => vecEuclideanNorm (F y)) (sobolevTwoStar d) (volumeOn Ω) ≤ C * L := by
    calc
      _ ≤ ENNReal.ofReal Cflat * eLpNorm (uncenteredBallMaximal D) (sobolevTwoStar d) (volumeOn Ω) := hFhigh
      _ ≤ ENNReal.ofReal Cflat * (ENNReal.ofReal CM * (L * CS)) :=
        mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (hmax.trans (mul_le_mul_right hD _))) _
      _ = (ENNReal.ofReal Cflat * ENNReal.ofReal CM) * CS * L := by ac_rfl
      _ ≤ _ := by
        dsimp only [C]
        gcongr
        exact le_max_right _ _
  have hDv : eLpNorm D (sobolevTwoStar d) volume ≤ C * L := by
    refine hD.trans ?_
    rw [mul_comm L CS, ← one_mul CS]
    dsimp only [C]
    gcongr
    exact le_max_left _ _
  constructor
  · have hh := restrict_test_high_norm hd (μ := volume) hDc.aestronglyMeasurable S
    exact hh.trans (by gcongr)
  · have hh := restrict_test_high_norm hd hFm.aestronglyMeasurable S
    rw [hSμ] at hh
    have hvol : (volumeOn Ω) S = volume S := by
      rw [volumeOn, Measure.restrict_apply hS, inter_eq_left.mpr hSΩ]
    rw [hvol] at hh
    exact hh.trans (by gcongr)

end IsotropicDrift.Construction

end
