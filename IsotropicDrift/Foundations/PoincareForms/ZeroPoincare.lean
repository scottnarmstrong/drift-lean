/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PoincareForms.Domains
public import IsotropicDrift.Foundations.PoincareForms.ZeroTrace
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceProof
import PDEFoundation.Sobolev.Inequalities.SmoothZeroBoundaryPoincare
import PDEFoundation.Sobolev.W1p.EuclideanGradient
import PDEFoundation.Measure.AxisBoxVolume

/-! # Poincaré's inequality for zero boundary values

`‖v‖_{L^p(U)} ≤ C(d) D ‖∇v‖_{L^p(U)}` for `v` with zero boundary values on an open
set `U` of Euclidean diameter at most `D`, uniformly in `1 ≤ p < ∞` (used at
Sections 6, 11 and 15,
where also `p = 1`). No convexity of `U` is assumed.

For `1 < p` this wraps
`PDE.eLpNormOn_testFunction_le_two_pow_add_one_mul_diameter_grad` on an enclosing
ball; for `p = 1` it combines `PDE.SobolevWholeSpaceProof.result` with Hölder's
inequality.
-/

public section

namespace IsotropicDrift.Foundations.PoincareForms

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d : ℕ} {U : Set (Vec d)}

private theorem vecEuclideanNorm_le_sum_abs (v : Vec d) :
    vecEuclideanNorm v ≤ ∑ i, |v i| := by
  unfold vecEuclideanNorm
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  rw [vecNormSq_eq_sum_sq]
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |v i|)
    (fun i _ => abs_nonneg _)
  simpa only [sq_abs] using h

/-- The `L^p` norm of the Euclidean magnitude is at most the sum of the
coordinate norms. -/
theorem eLpNorm_vecEuclideanNorm_le_sum {μ : Measure (Vec d)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F : Vec d → Vec d} (hF : ∀ i, AEStronglyMeasurable (fun x => F x i) μ) :
    eLpNorm (fun x => vecEuclideanNorm (F x)) p μ ≤
      ∑ i, eLpNorm (fun x => F x i) p μ := by
  have habs (i : Fin d) : AEStronglyMeasurable (fun x => |F x i|) μ :=
    continuous_abs.comp_aestronglyMeasurable (hF i)
  have h1 : eLpNorm (fun x => vecEuclideanNorm (F x)) p μ ≤
      eLpNorm (∑ i, fun x => |F x i|) p μ := by
    refine eLpNorm_mono_ae_real ?_ (ae_of_all _ fun x => ?_)
    · exact continuous_vecEuclideanNorm.comp_aestronglyMeasurable
        ((aemeasurable_pi_iff.2 fun i => (hF i).aemeasurable).aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _), Finset.sum_apply]
      exact vecEuclideanNorm_le_sum_abs _
  refine h1.trans ((eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ => ?_))
  exact (eLpNorm_congr_norm_ae (habs i) (hF i) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])).le

private theorem le_of_approx {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1pFunction U p) (a : u.SupportedSmoothApproximation) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ n, eLpNorm (a.approx n) p (volume.restrict U) ≤
      K * eLpNorm (fun x => vecEuclideanNorm (classicalGradient (a.approx n) x)) p
        (volume.restrict U)) :
    eLpNorm u.toFun p (volume.restrict U) ≤
      K * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) p (volume.restrict U) := by
  have hp : 1 ≤ p := Fact.out
  let μ := volume.restrict U
  let e (n : ℕ) := eLpNorm (a.approx n - u.toFun) p μ
  let g (n : ℕ) := ∑ i : Fin d,
    eLpNorm (fun x => classicalGradient (a.approx n) x i - u.grad x i) p μ
  have he : Tendsto e atTop (𝓝 0) := a.tendsto_value
  have hg : Tendsto g atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun (i : Fin d) _ => a.tendsto_grad i
    simpa only [Finset.sum_const_zero, classicalGradient_apply, g, μ, volumeOn] using this
  have hmeas (n : ℕ) (i : Fin d) :
      AEStronglyMeasurable (fun x => classicalGradient (a.approx n) x i) μ := by
    have hc : Continuous fun x => (fderiv ℝ (a.approx n) x) (basisVec i) :=
      ((a.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
    exact hc.aestronglyMeasurable
  have humeas (i : Fin d) : AEStronglyMeasurable (fun x => u.grad x i) μ :=
    (u.gradMemLp i).aestronglyMeasurable
  have hbound (n : ℕ) : eLpNorm u.toFun p μ ≤
      K * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) p μ + g n) + e n := by
    have hv : eLpNorm u.toFun p μ ≤ eLpNorm (a.approx n) p μ + e n := by
      have := eLpNorm_sub_le (μ := μ) (f := a.approx n) (g := a.approx n - u.toFun) hp
      rwa [sub_sub_cancel] at this
    have hG : eLpNorm (fun x => vecEuclideanNorm (classicalGradient (a.approx n) x)) p μ ≤
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) p μ + g n := by
      have hdm (i : Fin d) : AEStronglyMeasurable
          (fun x => classicalGradient (a.approx n) x i - u.grad x i) μ :=
        (hmeas n i).sub (humeas i)
      have hnm {F : Vec d → Vec d} (hF : ∀ i, AEStronglyMeasurable (fun x => F x i) μ) :
          AEStronglyMeasurable (fun x => vecEuclideanNorm (F x)) μ :=
        continuous_vecEuclideanNorm.comp_aestronglyMeasurable
          ((aemeasurable_pi_iff.2 fun i => (hF i).aemeasurable).aestronglyMeasurable)
      let D : Vec d → Vec d := fun x => classicalGradient (a.approx n) x - u.grad x
      have h1 : eLpNorm (fun x => vecEuclideanNorm (classicalGradient (a.approx n) x)) p μ ≤
          eLpNorm ((fun x => vecEuclideanNorm (u.grad x)) +
            fun x => vecEuclideanNorm (D x)) p μ := by
        refine eLpNorm_mono_ae_real (hnm (hmeas n)) (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _), Pi.add_apply]
        have := vecEuclideanNorm_add_le (u.grad x) (D x)
        rwa [show u.grad x + D x = classicalGradient (a.approx n) x from
          add_sub_cancel _ _] at this
      exact h1.trans ((eLpNorm_add_le hp).trans
        (add_le_add le_rfl (eLpNorm_vecEuclideanNorm_le_sum hp (F := D) hdm)))
    exact hv.trans (add_le_add ((h n).trans (mul_le_mul_right hG K)) le_rfl)
  have hlim : Tendsto
      (fun n => K * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) p μ + g n) + e n) atTop
      (𝓝 (K * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) p μ + 0) + 0)) :=
    (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hg) (Or.inr hK)).add he
  rw [add_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hbound

/-- Poincaré's inequality for zero boundary values on an open set of Euclidean
diameter at most `D`, uniformly in the exponent. -/
theorem exists_poincare_zeroBoundary (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 ≤ p → ∀ (U : Set (Vec d)), IsOpen U → ∀ D : ℝ,
      HasEuclideanDiameterLE U D → ∀ u : W1pFunction U (ENNReal.ofReal p),
        u.HasSupportedSmoothApproximation →
        eLpNorm u.toFun (ENNReal.ofReal p) (volume.restrict U) ≤
          ENNReal.ofReal (C * D) *
            eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
              (volume.restrict U) := by
  obtain ⟨S, hS, hSob⟩ := SobolevWholeSpaceProof.result d hd
  refine ⟨max (((2 : ℝ) ^ d + 1) * 4) (4 * S),
    lt_max_of_lt_left (by positivity), ?_⟩
  intro p hp U hU D hD u happ
  rcases U.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hDpos : 0 < D := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x0 hx0
    obtain ⟨y, hy⟩ := exists_ne x0
    let t := ε / (2 * ‖y - x0‖)
    have hn : 0 < ‖y - x0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    have ht : 0 < t := by positivity
    have hz : x0 + t • (y - x0) ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]
      have : t * ‖y - x0‖ = ε / 2 := by
        simp only [t]
        field_simp
      linarith only [this, hε]
    have h1 := hD hz hx0
    rw [add_sub_cancel_left] at h1
    refine lt_of_lt_of_le ?_ h1
    refine lt_of_lt_of_le ?_ (norm_le_vecEuclideanNorm _)
    exact norm_pos_iff.mpr (smul_ne_zero ht.ne' (sub_ne_zero.mpr hy))
  have h2D : 0 < 2 * D := by positivity
  have hsub : U ⊆ euclideanBall x0 (2 * D) := fun x hx =>
    (mem_euclideanBall_iff_vecEuclideanNorm_lt h2D).mpr
      ((hD hx hx0).trans_lt (by linarith))
  have hq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hq⟩
  rcases hp.eq_or_lt with rfl | hp1
  · have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    have h1 := (hSob 1 le_rfl hd').2 U hU u happ
    have hfac : S * (1 * ((d : ℝ) - 1) / ((d : ℝ) - 1)) = S := by
      rw [one_mul, div_self (sub_pos.mpr hd').ne', mul_one]
    rw [hfac] at h1
    have hs : (1 : ℝ) ≤ sobolevConjugate d 1 := by
      rw [sobolevConjugate, mul_one, le_div_iff₀ (sub_pos.mpr hd')]
      linarith
    have hs' : ENNReal.ofReal 1 ≤ ENNReal.ofReal (sobolevConjugate d 1) :=
      ENNReal.ofReal_le_ofReal hs
    have hexp : 1 / (ENNReal.ofReal 1).toReal -
        1 / (ENNReal.ofReal (sobolevConjugate d 1)).toReal = 1 / (d : ℝ) := by
      rw [ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal (zero_le_one.trans hs),
        sobolevConjugate, mul_one, one_div_div]
      have : (d : ℝ) ≠ 0 := (zero_lt_one.trans hd').ne'
      field_simp
      ring
    have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U) hs'
      u.memLp.aestronglyMeasurable
    rw [hexp, Measure.restrict_apply_univ] at hH
    have hvol : volume U ≤ ENNReal.ofReal ((4 * D) ^ d) := by
      have h4 : 0 < 4 * D := by positivity
      rw [← volume_cube x0 h4]
      refine measure_mono fun x hx => ?_
      rw [cube_eq_metric_ball x0 h4, Metric.mem_ball, dist_eq_norm]
      exact ((norm_le_vecEuclideanNorm _).trans (hD hx hx0)).trans_lt (by linarith)
    have hvol' : volume U ^ (1 / (d : ℝ)) ≤ ENNReal.ofReal (4 * D) := by
      refine (ENNReal.rpow_le_rpow hvol (by positivity)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
        Real.pow_rpow_inv_natCast (by positivity) (by omega)]
    refine hH.trans ?_
    refine (mul_le_mul' h1 hvol').trans ?_
    rw [mul_right_comm, ← ENNReal.ofReal_mul hS.le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    calc S * (4 * D) = (4 * S) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hDpos.le
  · obtain ⟨a⟩ := happ
    refine (le_of_approx u a ENNReal.ofReal_ne_top fun n => ?_).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hDpos.le)) _)
    let φ : WeakTestFunction (euclideanBall x0 (2 * D)) :=
      { toFun := a.approx n
        contDiff := a.approx_smooth n
        hasCompactSupport := a.approx_hasCompactSupport n
        tsupport_subset := (a.approx_tsupport_subset n).trans hsub }
    have hdiam : HasEuclideanDiameterLE (euclideanBall x0 (2 * D)) (4 * D) := by
      have := hasEuclideanDiameterLE_euclideanBall x0 h2D
      rwa [show 2 * (2 * D) = 4 * D by ring] at this
    have h := eLpNormOn_testFunction_le_two_pow_add_one_mul_diameter_grad (by omega)
      (isOpenBoundedConvexDomain_euclideanBall x0 h2D) hdiam (by positivity) hp1 φ
    have hrestrict {f : Vec d → ℝ} (hfm : AEStronglyMeasurable f volume)
        (hf : Function.support f ⊆ U) :
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (euclideanBall x0 (2 * D))) =
          eLpNorm f (ENNReal.ofReal p) (volume.restrict U) := by
      rw [eLpNorm_restrict_eq_of_support_subset hfm (hf.trans hsub),
        eLpNorm_restrict_eq_of_support_subset hfm hf]
    have hmv : AEStronglyMeasurable (a.approx n) volume :=
      (a.approx_smooth n).continuous.aestronglyMeasurable
    have hmg : AEStronglyMeasurable
        (fun x => vecEuclideanNorm (classicalGradient (a.approx n) x)) volume := by
      refine continuous_vecEuclideanNorm.comp_aestronglyMeasurable
        (Continuous.aestronglyMeasurable (continuous_pi fun i => ?_))
      exact ((a.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
    have hsv : Function.support (a.approx n) ⊆ U :=
      (subset_tsupport _).trans (a.approx_tsupport_subset n)
    have hsg : Function.support
        (fun x => vecEuclideanNorm (classicalGradient (a.approx n) x)) ⊆ U := by
      intro x hx
      by_contra hxU
      apply hx
      have h0 : fderiv ℝ (a.approx n) x = 0 :=
        fderiv_of_notMem_tsupport ℝ fun h => hxU (a.approx_tsupport_subset n h)
      have : classicalGradient (a.approx n) x = 0 := by
        funext i
        rw [classicalGradient_apply, h0]
        rfl
      change vecEuclideanNorm (classicalGradient (a.approx n) x) = 0
      rw [this]
      exact vecEuclideanNorm_eq_zero_iff.mpr rfl
    unfold eLpNormOn euclideanFieldELpNormOn at h
    unfold eLpNormOn volumeOn at h
    change eLpNorm (a.approx n) _ (volume.restrict (euclideanBall x0 (2 * D))) ≤
      _ * eLpNorm (fun x => vecEuclideanNorm (classicalGradient (a.approx n) x)) _
        (volume.restrict (euclideanBall x0 (2 * D))) at h
    rw [hrestrict hmv hsv, hrestrict hmg hsg, ← mul_assoc] at h
    exact h

end IsotropicDrift.Foundations.PoincareForms

end
