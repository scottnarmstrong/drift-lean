/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.HarmonicSpace
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
import PDEFoundation.Measure.LpPower
import PDEFoundation.Sobolev.H1.Pairing
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Laplacian tests for the harmonic projection

The Hessian identity and the critical Sobolev inequality control the
gradient of a Laplacian test. Integration by parts requires only the
weak gradient of the fill.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal NNReal

namespace IsotropicDrift.Construction

open Foundations.NeumannForms

variable {d : ℕ}

private theorem norm_lapLp_eq_whole {x : Vec d} {r : ℝ} (φ : testSpace x r) :
    ENNReal.ofReal ‖lapLp x r φ‖ = eLpNorm (lap φ.1) 2 volume := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  change eLpNorm ((memLp_lap φ).toLp (lap φ.1)) 2 (volumeOn (euclideanBall x r)) = _
  rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_lap φ))]
  exact eLpNorm_restrict_eq_of_support_subset (isTest_lap φ.2.1).smooth.continuous.aestronglyMeasurable
    (fun _ hy => φ.2.2 (by by_contra hn; exact hy (lap_eq_zero_of_notMem hn)))

private theorem isTest_hessian_norm_le {x : Vec d} {r : ℝ} (φ : testSpace x r)
    (i j : Fin d) : eLpNorm (pd i (pd j φ.1)) 2 volume ≤ ENNReal.ofReal ‖lapLp x r φ‖ := by
  let f := pd i (pd j φ.1)
  have hf := (φ.2.1.pd j).pd i
  have hL := isTest_lap φ.2.1
  have hfLp : MemLp f 2 volume := hf.smooth.continuous.memLp_of_hasCompactSupport hf.compact
  have hLLp : MemLp (lap φ.1) 2 volume := hL.smooth.continuous.memLp_of_hasCompactSupport hL.compact
  have hnon (a b : Fin d) : 0 ≤ ∫ y, (pd a (pd b φ.1) y) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hb : ∫ y, f y ^ 2 ≤ ∫ y, (lap φ.1 y) ^ 2 := by
    rw [← sum_integral_sq_hessian φ.2.1]
    exact (Finset.single_le_sum (f := fun b => ∫ y, (pd i (pd b φ.1) y) ^ 2)
      (fun b _ => hnon i b) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ∫ y, (pd a (pd b φ.1) y) ^ 2)
        (fun a _ => Finset.sum_nonneg fun b _ => hnon a b) (Finset.mem_univ i))
  rw [← toReal_eLpNorm_two_sq_eq_integral_sq hfLp,
    ← toReal_eLpNorm_two_sq_eq_integral_sq hLLp] at hb
  rw [norm_lapLp_eq_whole]
  exact (ENNReal.toReal_le_toReal hfLp.eLpNorm_ne_top hLLp.eLpNorm_ne_top).mp
    (le_of_sq_le_sq hb ENNReal.toReal_nonneg)

private theorem sobolev_exp_ge_one (hd : 3 ≤ d) : 1 ≤ (sobolevTwoStar d : ℝ≥0∞) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [sobolevTwoStar_coe_eq_ofReal_sobolevConjugate_two hd, ENNReal.one_le_ofReal,
    sobolevConjugate]
  have hden : 0 < (d : ℝ) - 2 := by linarith only [hd']
  exact (le_div_iff₀ hden).mpr (by linarith only [hd'])

/-- The critical-exponent seminorm of the gradient of a smooth compact
Laplacian test is controlled by its Laplacian in L². -/
theorem eLpNorm_test_gradient_twoStar_le (hd : 3 ≤ d)
    {x : Vec d} {r : ℝ} (φ : testSpace x r) :
    eLpNorm (fun y => vecEuclideanNorm (classicalGradient φ.1 y)) (sobolevTwoStar d) volume ≤
      ENNReal.ofReal ‖lapLp x r φ‖ *
        ((d : ℝ≥0∞) * ((d : ℝ≥0∞) * eLpNormLESNormFDerivOfEqInnerConst
          (volume : Measure (Vec d)) (2 : ℝ≥0))) := by
  let q := sobolevTwoStar d
  let C := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Vec d)) (2 : ℝ≥0)
  have hpd (i : Fin d) :
      eLpNorm (pd i φ.1) q volume ≤ C * ((d : ℝ≥0∞) * ENNReal.ofReal ‖lapLp x r φ‖) := by
    have hi := φ.2.1.pd i
    refine (eLpNorm_sobolevTwoStar_le_sum_eLpNorm_fderiv_apply_basisVec hd
      (hi.smooth.of_le (by simp)) hi.compact).trans ?_
    apply mul_le_mul_right
    calc
      _ ≤ ∑ _ : Fin d, ENNReal.ofReal ‖lapLp x r φ‖ :=
        Finset.sum_le_sum fun j _ => isTest_hessian_norm_le φ j i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : Continuous (fun y => vecEuclideanNorm (classicalGradient φ.1 y)) :=
    continuous_vecEuclideanNorm.comp (continuous_pi fun i => (φ.2.1.pd i).smooth.continuous)
  calc
    _ ≤ eLpNorm (∑ i : Fin d, fun y => |pd i φ.1 y|) q volume := by
      apply eLpNorm_mono_ae hc.aestronglyMeasurable
      filter_upwards with y
      rw [Finset.sum_apply, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      exact vecEuclideanNorm_le_sum_abs _
    _ ≤ ∑ i : Fin d, eLpNorm (fun y => |pd i φ.1 y|) q volume :=
      eLpNorm_sum_le (sobolev_exp_ge_one hd)
    _ ≤ ∑ _ : Fin d, C * ((d : ℝ≥0∞) * ENNReal.ofReal ‖lapLp x r φ‖) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [← Real.norm_eq_abs, eLpNorm_norm _ (φ.2.1.pd i).smooth.continuous.aestronglyMeasurable]
      exact hpd i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (d : ℝ≥0∞) * (C * ((d : ℝ≥0∞) * ENNReal.ofReal ‖lapLp x r φ‖)) =
        ENNReal.ofReal ‖lapLp x r φ‖ * ((d : ℝ≥0∞) * ((d : ℝ≥0∞) * C))
      ac_rfl

/-- Weak integration by parts of the fill against the Laplacian test. -/
theorem integral_fill_mul_laplacian {x : Vec d} {r : ℝ}
    (H : H1Function (euclideanBall x r)) (φ : testSpace x r) :
    (∫ y in euclideanBall x r, H y * lap φ.1 y) =
      -∫ y in euclideanBall x r, vecDot (H.grad y) (classicalGradient φ.1 y) := by
  let Q := euclideanBall x r
  have hLp {f : Vec d → ℝ} (h : IsTest f) : MemLp f 2 (volumeOn Q) :=
    h.smooth.continuous.memLp_of_hasCompactSupport h.compact
  have hint (i : Fin d) : IntegrableOn (fun y => H y * pd i (pd i φ.1) y) Q :=
    integrableOn_mul_of_memL2On H.memL2 (hLp ((φ.2.1.pd i).pd i))
  have hgrad (i : Fin d) : IntegrableOn (fun y => H.grad y i * pd i φ.1 y) Q :=
    integrableOn_mul_of_memL2On (H.gradMemL2 i) (hLp (φ.2.1.pd i))
  have hibp (i : Fin d) : (∫ y in Q, H y * pd i (pd i φ.1) y) =
      -∫ y in Q, H.grad y i * pd i φ.1 y :=
    H.hasWeakGradient i _ (φ.2.1.pd i).smooth (φ.2.1.pd i).compact
      (tsupport_fderiv_apply_subset ℝ _ |>.trans φ.2.2)
  change (∫ y in Q, H y * ∑ i, pd i (pd i φ.1) y) =
    -∫ y in Q, ∑ i, H.grad y i * pd i φ.1 y
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hint i), integral_finsetSum _ (fun i _ => hgrad i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hibp i

end IsotropicDrift.Construction

end
