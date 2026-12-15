/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.BallInterior
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # From the interior estimate to a whole-space estimate

Section 8 of an earlier version. For compactly supported smooth
solutions and data, the quadratic term in the interior estimate vanishes
after unnormalizing on expanding balls when the exponent is above two.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.CZ

open PDE

noncomputable section

variable {d : ℕ}

private theorem fieldMeanNorm_eq_volume_factor {U : Set (Vec d)} {p : ℝ}
    (hp : 0 < p) (hU : volume U < ⊤) {F : Vec d → Vec d} :
    fieldMeanNorm U p F = (volume U).toReal ^ (-(1 / p)) *
      (eLpNorm (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p) (volumeOn U)).toReal := by
  change (eLpMeanNormOn U (ENNReal.ofReal p) (fun x => vecEuclideanNorm (F x))).toReal = _
  rw [eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hU, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hp.le, Real.inv_rpow ENNReal.toReal_nonneg, Real.rpow_neg ENNReal.toReal_nonneg]
  rfl

private theorem eventually_support_subset_ball {u : Vec d → ℝ} (hu : HasCompactSupport u) :
    ∀ᶠ R : ℝ in atTop, tsupport u ⊆ euclideanBall 0 (R / 2) := by
  have hc : IsCompact (tsupport u) := hu
  obtain ⟨M, hM⟩ := hc.bddAbove_image (continuous_vecEuclideanNorm.continuousOn)
  filter_upwards [eventually_gt_atTop (max 0 (2 * M))] with R hR x hx
  have hR₀ : 0 < R := (le_max_left _ _).trans_lt hR
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (half_pos hR₀), sub_zero]
  exact (hM (mem_image_of_mem _ hx)).trans_lt (by linarith [lt_of_le_of_lt (le_max_right 0 (2 * M)) hR])

private theorem gradient_eq_zero_off_support {u : Vec d → ℝ} {x : Vec d}
    (hx : x ∉ tsupport u) : classicalGradient u x = 0 := by
  funext i
  by_contra hi
  exact hx (support_euclideanCoordDeriv_subset_tsupport i u hi)

private theorem compact_gradient_memLp {u : Vec d → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (huc : HasCompactSupport u) (q : ENNReal) :
    MemLp (fun x => vecEuclideanNorm (classicalGradient u x)) q volume := by
  have hg : ContDiff ℝ 1 u := hu.of_le (by simp)
  refine (continuous_vecEuclideanNorm.comp hg.continuous_classicalGradient).memLp_of_hasCompactSupport
    (HasCompactSupport.intro huc fun x hx => ?_)
  change vecEuclideanNorm (classicalGradient u x) = 0
  exact vecEuclideanNorm_eq_zero_iff.mpr (gradient_eq_zero_off_support hx)

private theorem mk_smooth_ball_h1 {u : Vec d → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (huc : HasCompactSupport u) (R : ℝ) :
    ∃ w : H1Function (euclideanBall 0 R), w.toFun = u ∧ w.grad = classicalGradient u := by
  exact ⟨(W1pFunction.ofContDiff (isOpen_euclideanBall 0 R) (hu.of_le (by simp))
    huc (2 : ENNReal)).toH1Function, rfl, rfl⟩

private theorem sqrt_integralAverage_eq {u : Vec d → ℝ}
    {R : ℝ} (hs : tsupport u ⊆ euclideanBall 0 R) :
    Real.sqrt (integralAverage (euclideanBall 0 R) (fun x => vecNormSq (classicalGradient u x))) =
      (volume (euclideanBall (0 : Vec d) R)).toReal ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (∫ x, vecNormSq (classicalGradient u x)) := by
  let V := euclideanBall (0 : Vec d) R
  let f := fun x => vecNormSq (classicalGradient u x)
  have hf : Function.support f ⊆ V := fun x hx => by
    by_contra hn
    apply hx
    change vecNormSq (classicalGradient u x) = 0
    rw [gradient_eq_zero_off_support (fun h => hn (hs h))]
    simp [vecNormSq, vecDot]
  have he : (∫ x in V, f x) = ∫ x, f x := by
    rw [← integral_indicator (measurableSet_euclideanBall _ _), indicator_eq_self.mpr hf]
  change Real.sqrt (integralAverage V f) = _
  rw [integralAverage, he, Real.sqrt_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    Real.sqrt_eq_rpow, Real.inv_rpow ENNReal.toReal_nonneg, Real.rpow_neg ENNReal.toReal_nonneg]

private theorem volume_round_ball_tendsto_atTop (hd : 0 < d) :
    Tendsto (fun R : ℝ => (volume (euclideanBall (0 : Vec d) R)).toReal) atTop atTop := by
  refine (((tendsto_pow_atTop (Nat.ne_of_gt hd)).const_mul_atTop
    (volume_euclideanBall_toReal_pos (0 : Vec d) one_pos))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [volume_euclideanBall_toReal_eq_unit_mul_of_pos (0 : Vec d) hR, mul_comm]

/-- An identity-coefficient weak equation for a smooth compactly supported solution
on all balls yields the unnormalized whole-space gradient estimate above exponent two. -/
theorem exists_whole_space_laplacian_gradient_bound (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p : ℝ}, 2 < p →
      ∀ {u : Vec d → ℝ} {F : Vec d → Vec d},
        ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → Continuous F → HasCompactSupport F →
        (∀ R > 0, ∀ w : H1Function (euclideanBall (0 : Vec d) R),
          w.toFun = u → w.grad = classicalGradient u →
          IsWeakDivergenceFormSolutionOn (fun _ => (1 : Mat d)) (euclideanBall 0 R) w 0 F) →
        eLpNorm (fun x => vecEuclideanNorm (classicalGradient u x)) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * p) * eLpNorm (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := exists_ball_interior_gradient_bound d hd
  refine ⟨C, hC, fun {p} hp {u F} hu huc hF hFc hweak => ?_⟩
  have hp₀ : 0 < p := by linarith
  have hC₀ : 0 ≤ C := by linarith
  let q := ENNReal.ofReal p
  let g := fun x => vecEuclideanNorm (classicalGradient u x)
  let f := fun x => vecEuclideanNorm (F x)
  have hgm : MemLp g q volume := compact_gradient_memLp hu huc q
  have hfm : MemLp f q volume :=
    (continuous_vecEuclideanNorm.comp hF).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hFc fun x hx => by
        change vecEuclideanNorm (F x) = 0
        exact vecEuclideanNorm_eq_zero_iff.mpr (image_eq_zero_of_notMem_tsupport hx))
  rw [← ENNReal.toReal_le_toReal hgm.eLpNorm_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfm.eLpNorm_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC₀ hp₀.le)]
  let m := fun R => (volume (euclideanBall (0 : Vec d) R)).toReal
  let E := Real.sqrt (∫ x, vecNormSq (classicalGradient u x))
  have hlim : Tendsto (fun R : ℝ => C * (m R ^ (1 / p - 1 / 2) * E +
        p * (eLpNorm f q volume).toReal)) atTop (𝓝 (C * p * (eLpNorm f q volume).toReal)) := by
    have hneg : 1 / 2 - 1 / p > 0 := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hp)
    have hdec := (tendsto_rpow_neg_atTop hneg).comp (volume_round_ball_tendsto_atTop hd)
    have ht := (hdec.mul_const E).add_const (p * (eLpNorm f q volume).toReal)
    simpa only [Function.comp_def, neg_sub, zero_mul, zero_add, mul_assoc] using ht.const_mul C
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_support_subset_ball huc] with R hR hs
  let B := euclideanBall (0 : Vec d) R
  let V := euclideanBall (0 : Vec d) (R / 2)
  have hhalf : 0 < R / 2 := by positivity
  have hsub : V ⊆ B := euclideanBall_mono hhalf.le (by linarith)
  obtain ⟨w, hw, hgrad⟩ := mk_smooth_ball_h1 hu huc R
  have hpdef : IsMatrixPerturbationLE (1 / (C * p)) (1 : Mat d) 1 := by
    intro v
    rw [sub_self, show matVecMul (0 : Mat d) v = 0 from Matrix.zero_mulVec v,
      vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg hC₀ hp₀.le)) (vecEuclideanNorm_nonneg _)
  obtain ⟨_, _, hest⟩ := hb hp.le hR 0 (fun _ => (1 : Mat d))
    (fun _ _ => aemeasurable_const) (Eventually.of_forall fun _ => hpdef)
    w F (fun i => ((continuous_apply i).comp hF).aestronglyMeasurable)
    (hfm.restrict B) (hweak R hR w hw hgrad)
  rw [hgrad, fieldMeanNorm_eq_volume_factor hp₀ (volume_euclideanBall_ne_top 0 hhalf.le).lt_top,
    fieldMeanNorm_eq_volume_factor hp₀ (volume_euclideanBall_ne_top 0 hR.le).lt_top,
    sqrt_integralAverage_eq (hs.trans hsub)] at hest
  have hgs : Function.support g ⊆ V := fun x hx => hs (by
    by_contra hn
    exact hx (vecEuclideanNorm_eq_zero_iff.mpr (gradient_eq_zero_off_support hn)))
  rw [eLpNorm_restrict_eq_of_support_subset hgm.aestronglyMeasurable hgs] at hest
  have hm : 0 < m R := volume_euclideanBall_toReal_pos _ hR
  have hmhalf : 0 < m (R / 2) := volume_euclideanBall_toReal_pos _ hhalf
  have hmle : m (R / 2) ≤ m R := ENNReal.toReal_mono (volume_euclideanBall_ne_top _ hR.le) (measure_mono hsub)
  have hfac := Real.rpow_le_rpow_of_nonpos hmhalf hmle (neg_nonpos.mpr (by positivity : 0 ≤ 1 / p))
  have hleft := mul_le_mul_of_nonneg_right hfac (ENNReal.toReal_nonneg (a := eLpNorm g q volume))
  have hfrest : (eLpNorm f q (volumeOn B)).toReal ≤ (eLpNorm f q volume).toReal :=
    ENNReal.toReal_mono hfm.eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  have hright := mul_le_mul_of_nonneg_left hfrest (Real.rpow_nonneg hm.le (-(1 / p)))
  have h₁ : m R ^ (-(1 / p)) * (eLpNorm g q volume).toReal ≤
      C * (m R ^ (-(1 / 2 : ℝ)) * E +
        p * (m R ^ (-(1 / p)) * (eLpNorm f q volume).toReal)) :=
    hleft.trans (hest.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hright hp₀.le)) hC₀))
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hm (-(1 / p)))
  calc
    _ ≤ _ := h₁
    _ = m R ^ (-(1 / p)) *
        (C * (m R ^ (1 / p - 1 / 2) * E + p * (eLpNorm f q volume).toReal)) := by
      have he : m R ^ (-(1 / p)) * m R ^ (1 / p - 1 / 2) = m R ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hm]
        congr 1
        ring
      rw [← he]
      ring

end

end IsotropicDrift.Foundations.CZ
