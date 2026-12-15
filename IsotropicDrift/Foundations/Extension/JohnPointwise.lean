/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.JohnChains
public import IsotropicDrift.Foundations.Extension.ComponentInterpolation

/-!
# Pointwise John-domain Poincaré estimate

Section 4 of an earlier version. Telescope between averages at dyadically
decreasing path times. The sum of the path scales is finite, yielding a
first-order maximal-function estimate relative to the fixed root average.
-/

public section

open MeasureTheory Set Metric Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}

private theorem integral_ball_inter_div_le_maximal (hd : 0 < d) (hV : IsOpen V)
    {f : Vec d → ℝ} (hf : IntegrableOn f V) (hf₀ : ∀ y, 0 ≤ f y)
    (x : Vec d) {t : ℝ} (ht : 0 < t) (hfin : uncenteredBallMaximal (V.indicator f) x ≠ ⊤) :
    (∫ y in ball x (2 * t) ∩ V, f y) / t ^ d ≤
      ((3 * Real.sqrt (d : ℝ)) ^ d * (volume (euclideanBall (0 : Vec d) 1)).toReal) *
        (uncenteredBallMaximal (V.indicator f) x).toReal := by
  let D := Real.sqrt (d : ℝ)
  let R := 3 * D * t
  let S := ball x (2 * t) ∩ V
  have hD : 0 < D := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hd)
  have hR : 0 < R := by dsimp [R]; positivity
  have hS : MeasurableSet S := isOpen_ball.measurableSet.inter hV.measurableSet
  have hsub : S ⊆ euclideanBall x R := by
    intro y hy
    have hy' := mem_ball.mp hy.1
    have hnorm := vecEuclideanNorm_le_sqrt_natCast_mul_norm (y - x)
    rw [← dist_eq_norm] at hnorm
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr (hnorm.trans_lt ?_)
    change D * dist y x < 3 * D * t
    nlinarith only [mul_lt_mul_of_pos_left hy' hD, mul_pos hD ht]
  have hx : x ∈ euclideanBall x R := by
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hR
  have hin : IntegrableOn f S := hf.mono_set inter_subset_right
  have h := eLpNorm_restrict_le_powerBallMaximal hR (by norm_num : (0 : ℝ) < 1)
    hx hS hsub inter_subset_right hin.aestronglyMeasurable
  simp only [ENNReal.ofReal_one, div_one, ENNReal.rpow_one, powerBallMaximal,
    Real.rpow_one, uncenteredBallMaximal, abs_abs] at h
  rw [← ofReal_integral_abs_eq_eLpNorm_one hin] at h
  simp_rw [abs_of_nonneg (hf₀ _)] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (volume_euclideanBall_ne_top _ hR.le) hfin) h
  rw [ENNReal.toReal_ofReal (integral_nonneg hf₀), ENNReal.toReal_mul,
    volume_euclideanBall_toReal_eq_unit_mul_of_pos x hR] at h'
  have he : R ^ d = (3 * D) ^ d * t ^ d := mul_pow _ _ _
  rw [he] at h'
  apply (div_le_iff₀ (pow_pos ht _)).mpr
  exact h'.trans_eq (by ring)

private theorem tendsto_path_averages {u : Vec d → ℝ} (hu : Continuous u)
    {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (hc₁ : c ≤ 1)
    {x : Vec d} {γ : ℝ → Vec d} (hγ : γ 0 = x) (hlip : LipschitzOnWith 1 γ (Icc 0 T)) :
    Tendsto (fun k : ℕ => integralAverage
      (ball (γ (T * (1 / 2 : ℝ) ^ k)) (c * (T * (1 / 2 : ℝ) ^ k) / 8)) u) atTop (𝓝 (u x)) := by
  let t := fun k : ℕ => T * (1 / 2 : ℝ) ^ k
  have ht₀ (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have htT (k : ℕ) : t k ≤ T := mul_le_of_le_one_right hT.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  have htLim : Tendsto t atTop (𝓝 0) := by
    simpa only [t, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul T
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.continuousAt_iff.mp hu.continuousAt (ε / 2) (by positivity)
  filter_upwards [htLim.eventually (Iio_mem_nhds (half_pos hδ))] with k hk
  let S := ball (γ (t k)) (c * t k / 8)
  have hk' : t k < δ / 2 := hk
  have hr : 0 < c * t k / 8 := by positivity
  have hSt : (volume S).toReal > 0 := by
    rw [volume_ball_toReal _ hr]
    positivity
  have hSi : IntegrableOn u S :=
    (hu.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [Real.dist_eq]
  apply (abs_average_sub_le_of_bound isOpen_ball.measurableSet hSt hSi ?_).trans_lt
    (show ε / 2 < ε by linarith)
  intro y hy
  have hty := hlip.dist_le_mul (t k) ⟨(ht₀ k).le, htT k⟩ 0 (left_mem_Icc.mpr hT.le)
  rw [hγ, NNReal.coe_one, one_mul, Real.dist_eq, sub_zero, abs_of_pos (ht₀ k)] at hty
  have hy' : dist y (γ (t k)) < c * t k / 8 := mem_ball.mp hy
  have hdist : dist y x < δ := (dist_triangle y (γ (t k)) x).trans_lt (by
    nlinarith only [hy', hty, hk', hδ, mul_le_of_le_one_left (ht₀ k).le hc₁])
  rw [← Real.dist_eq]
  exact (huc hdist).le

/-- John paths bound the oscillation of continuous Sobolev data from one
root average by the path duration times a maximal function of the gradient. -/
theorem exists_abs_sub_rootAverage_le_maximal (d : ℕ) (hd : 0 < d) {c : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Set (Vec d)} {a : Vec d} {T : ℝ},
      IsOpen V → 0 < T → HasJohnPaths V a T c →
      ∀ u : W1pFunction V 1, Continuous u.toFun → ∀ x ∈ V,
        uncenteredBallMaximal (V.indicator (fun y => vecEuclideanNorm (u.grad y))) x ≠ ⊤ →
        |u.toFun x - integralAverage (ball a (c * T / 8)) u.toFun| ≤
          C * T * (uncenteredBallMaximal (V.indicator (fun y => vecEuclideanNorm (u.grad y))) x).toReal := by
  obtain ⟨K, hK, hstep⟩ := exists_abs_average_sub_average_le_john_step d hc hc₁
  let B := (3 * Real.sqrt (d : ℝ)) ^ d * (volume (euclideanBall (0 : Vec d) 1)).toReal
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨2 * K * B, by positivity, ?_⟩
  intro V a T hV hT hpaths u hu x hx hm
  obtain ⟨γ, h₀, h₁, hLip, hD⟩ := hpaths x hx
  let f := fun y => vecEuclideanNorm (u.grad y)
  let J := (uncenteredBallMaximal (V.indicator f) x).toReal
  let t := fun k : ℕ => T * (1 / 2 : ℝ) ^ k
  let m := fun k : ℕ => integralAverage (ball (γ (t k)) (c * t k / 8)) u.toFun
  have hJ : 0 ≤ J := ENNReal.toReal_nonneg
  have ht₀ (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have htT (k : ℕ) : t k ≤ T := mul_le_of_le_one_right hT.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hts (k : ℕ) : t (k + 1) = t k / 2 := by simp only [t, pow_succ]; ring
  have hin : IntegrableOn f V := memLp_one_iff_integrable.mp u.gradMemLp.memLp_vecEuclideanNorm
  have hdiff (k : ℕ) : |m (k + 1) - m k| ≤ K * B * J * t k := by
    have he := hstep (ht₀ k) (htT k) h₀ hLip hD u
    have hy := integral_ball_inter_div_le_maximal hd hV hin (fun _ => vecEuclideanNorm_nonneg _)
      x (ht₀ k) hm
    change |integralAverage (ball (γ (t k / 2)) (c * (t k / 2) / 8)) u.toFun - m k| ≤ _ at he
    rw [← hts k] at he
    apply he.trans
    have hmult : 0 ≤ K * t k := mul_nonneg hK (ht₀ k).le
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left hy hmult).trans_eq ?_) <;> ring
  have hb (k : ℕ) : |m k - m 0| ≤ K * B * J * (2 * T - 2 * t k) := by
    induction k with
    | zero => simp only [sub_self, abs_zero, t, pow_zero, mul_one, sub_self, mul_zero, le_refl]
    | succ k ih =>
        calc
          _ ≤ |m (k + 1) - m k| + |m k - m 0| := abs_sub_le _ _ _
          _ ≤ K * B * J * t k + K * B * J * (2 * T - 2 * t k) := add_le_add (hdiff k) ih
          _ = _ := by rw [hts]; ring
  have hl : Tendsto m atTop (𝓝 (u.toFun x)) := tendsto_path_averages hu hT hc hc₁ h₀ hLip
  have hh (k : ℕ) : |m k - m 0| ≤ 2 * K * B * T * J := by
    refine (hb k).trans ?_
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hK hB) hJ) (ht₀ k).le]
  have hh' := le_of_tendsto_of_tendsto' ((hl.sub tendsto_const_nhds).abs)
    (tendsto_const_nhds (x := 2 * K * B * T * J)) hh
  simpa only [m, t, pow_zero, mul_one, h₁] using hh'

end IsotropicDrift.Foundations.Extension
