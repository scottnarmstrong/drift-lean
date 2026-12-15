/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayDerivativeSplit
public import IsotropicDrift.Foundations.DeRham.ValueEstimate
public import IsotropicDrift.Foundations.DeRham.BoundedKernel

/-!
# Strong estimates for the two integrable derivative remainders

The two order-one kernels in the derivative decomposition have uniform
(L^p) bounds from the truncated ray majorant.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem measurable_truncatedProfileKernel {d : ℕ} {V : ℝ}
    {a : ℝ → ℝ} (ha : Measurable a) {g : Vec d → Vec d → ℝ}
    (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (truncatedProfileKernel V a g)) := by
  have hG : Measurable (fun p : (Vec d × Vec d) × ℝ =>
      g p.1.1 (p.1.1 + p.2 • (p.1.1 - p.1.2))) :=
    hg.comp (by fun_prop : Measurable (fun p : (Vec d × Vec d) × ℝ =>
      (p.1.1, p.1.1 + p.2 • (p.1.1 - p.1.2))))
  exact ((ha.comp measurable_snd).mul hG).stronglyMeasurable.integral_prod_right'.measurable

/-- The lower displacement kernel is measurable for a (C^1) density. -/
theorem measurable_lowerDisplacementRayKernel {d : ℕ} {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ 1 θ) (V : ℝ) (i k : Fin d) :
    Measurable (Function.uncurry (lowerDisplacementRayKernel θ V i k)) := by
  have ha : Measurable (lowerRayWeight d) := by
    have hs : Measurable (fun v : ℝ => if 1 < v then v ^ (d - 1) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (measurable_id.pow_const _) measurable_const
    have h : Measurable (fun v : ℝ => v * (1 + v) ^ (d - 2)) := by fun_prop
    exact h.sub hs
  exact measurable_truncatedProfileKernel ha (continuous_displacementDerivativeProfile hθ i k).measurable

/-- The base-point kernel is measurable for a (C^1) density. -/
theorem measurable_basePointRayKernel {d : ℕ} {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ 1 θ) (V : ℝ) (i k : Fin d) :
    Measurable (Function.uncurry (basePointRayKernel θ V i k)) := by
  have hD : Continuous (rayDensityDerivative θ k) :=
    (hθ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hm : Measurable (fun p : Vec d × Vec d => p.1 i - p.2 i) := by fun_prop
  have ha : Measurable (fun v : ℝ => v * (1 + v) ^ (d - 2)) := by fun_prop
  have hh : Measurable (Function.uncurry (fun (_ : Vec d) y => rayDensityDerivative θ k y)) :=
    hD.measurable.comp measurable_snd
  exact hm.mul (measurable_truncatedProfileKernel (V := V) ha hh)

private theorem rayDensityDerivative_support {d : ℕ} (θ : Vec d → ℝ) (k : Fin d) :
    Function.support (rayDensityDerivative θ k) ⊆ tsupport θ :=
  (subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ (basisVec k))

private theorem abs_lowerDisplacementRayKernel_le {d : ℕ} {θ : Vec d → ℝ}
    {c x z : Vec d} {V R M₀ M₁ : ℝ} {k : Fin d} (hd : 2 ≤ d) (hR : 0 < R)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hθB : tsupport θ ⊆ euclideanBall c R)
    (hθM : ∀ y, |θ y| ≤ M₀) (hDM : ∀ y, |rayDensityDerivative θ k y| ≤ M₁)
    (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R) (hne : x ≠ z)
    (i : Fin d) :
    |lowerDisplacementRayKernel θ V i k x z| ≤
      ((d : ℝ) + 1) * (M₀ + 2 * R * M₁) * (2 * R) * (4 * R) ^ (d - 2) /
        vecEuclideanNorm (x - z) ^ (d - 1) := by
  let g := fun x y => displacementDerivativeProfile θ x y i k
  have hzero (y : Vec d) (hy : y ∉ euclideanBall c R) : g x y = 0 := by
    have hθ0 : θ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hθB h))
    have hD0 : rayDensityDerivative θ k y = 0 :=
      Function.notMem_support.mp (fun h => hy (hθB (rayDensityDerivative_support θ k h)))
    change (if i = k then 1 else 0) * θ y + (y i - x i) * rayDensityDerivative θ k y = 0
    rw [hθ0, hD0, mul_zero, mul_zero, add_zero]
  have hsupp : Function.support (g x) ⊆ euclideanBall c R :=
    Function.support_subset_iff'.2 hzero
  have hG (y : Vec d) : |g x y| ≤ M₀ + 2 * R * M₁ := by
    by_cases hy : y ∈ euclideanBall c R
    · have hcoord : |y i - x i| ≤ 2 * R :=
        (abs_apply_le_vecEuclideanNorm (y - x) i).trans
          (vecEuclideanNorm_sub_le_ball_diameter hR hy hx)
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      have hδ : |(if i = k then (1 : ℝ) else 0)| ≤ 1 := by split <;> norm_num
      exact add_le_add ((mul_le_mul hδ (hθM y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        (mul_le_mul hcoord (hDM y) (abs_nonneg _) (by positivity))
    · rw [hzero y hy, abs_zero]
      positivity
  have hdim : 0 + 1 + (d - 2) = d - 1 := by omega
  simpa only [lowerDisplacementRayKernel, g, Nat.zero_add, pow_one, hdim] using
    abs_truncatedProfileKernel_le (e := 0) (a := lowerRayWeight d) (g := g) (V := V)
      hR (by positivity : 0 ≤ (d : ℝ) + 1) (by positivity : 0 ≤ M₀ + 2 * R * M₁)
      hx hz hne hsupp hG (fun v hv => by
        simpa only [pow_zero, one_mul] using abs_lowerRayWeight_le hd hv.le)

private theorem abs_basePointRayKernel_le {d : ℕ} {θ : Vec d → ℝ}
    {c x z : Vec d} {V R M : ℝ} (hd : 2 ≤ d) (hR : 0 < R) (hM : 0 ≤ M)
    (hθB : tsupport θ ⊆ euclideanBall c R) (i k : Fin d)
    (hDM : ∀ y, |rayDensityDerivative θ k y| ≤ M)
    (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R) (hne : x ≠ z) :
    |basePointRayKernel θ V i k x z| ≤
      M * (2 * R) ^ 2 * (4 * R) ^ (d - 2) / vecEuclideanNorm (x - z) ^ (d - 1) := by
  let ρ := vecEuclideanNorm (x - z)
  have hρ : 0 < ρ := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h := abs_truncatedProfileKernel_le (e := 1) (V := V) (g := fun _ y => rayDensityDerivative θ k y)
    (a := fun v => v * (1 + v) ^ (d - 2)) hR zero_le_one hM hx hz hne
    ((rayDensityDerivative_support θ k).trans hθB) hDM
    (fun v hv => by rw [pow_one, one_mul, abs_of_nonneg (by positivity)])
  have hexp : 1 + 1 + (d - 2) = d := by omega
  simp only [one_mul, hexp] at h
  rw [basePointRayKernel, abs_mul]
  calc
    _ ≤ ρ * (M * (2 * R) ^ 2 * (4 * R) ^ (d - 2) / ρ ^ d) :=
      mul_le_mul (abs_apply_le_vecEuclideanNorm (x - z) i) h (abs_nonneg _) hρ.le
    _ = _ := by
      change ρ * (M * (2 * R) ^ 2 * (4 * R) ^ (d - 2) / ρ ^ d) =
        M * (2 * R) ^ 2 * (4 * R) ^ (d - 2) / ρ ^ (d - 1)
      have he : d = (d - 1) + 1 := by omega
      rw [show ρ ^ d = ρ ^ (d - 1) * ρ by conv_lhs => rw [he, pow_succ]]
      field_simp [hρ.ne']

/-- A kernel dominated off the diagonal by (C|x-z|^{1-d}) on the enclosing
ball has the order-one Young bound, including at (p=1). -/
theorem eLpNorm_kernelIntegral_le_of_order_one {d : ℕ} {c : Vec d} {R C p : ℝ}
    (hd : 2 ≤ d) (hR : 0 < R) (hC : 0 ≤ C) (hp : 1 ≤ p)
    {K : Vec d → Vec d → ℝ} (hKm : Measurable (Function.uncurry K))
    (hK : ∀ x ∈ euclideanBall c R, ∀ z ∈ euclideanBall c R, x ≠ z →
      |K x z| ≤ C / vecEuclideanNorm (x - z) ^ (d - 1))
    {f : Vec d → ℝ} (hf : Integrable f) (hfB : Function.support f ⊆ euclideanBall c R) :
    eLpNorm (kernelIntegral K f) (ENNReal.ofReal p) (volume.restrict (euclideanBall c R)) ≤
      ENNReal.ofReal C * (eLpNorm (truncatedRayMajorant (d := d) (3 * R)) 1 volume *
        eLpNorm f (ENNReal.ofReal p) volume) := by
  let : NeZero d := ⟨by omega⟩
  have hK₁ : MemLp (truncatedRayMajorant (d := d) (3 * R)) 1 volume := by
    simpa only [ENNReal.ofReal_one] using memLp_truncatedRayMajorant (show 0 < d by omega)
      (r := 3 * R) (q := 1) (by positivity) zero_lt_one (by rw [mul_one]; linarith)
  refine eLpNorm_le_of_truncatedRayMajorant hp Measure.restrict_le_self hK₁ hf.aestronglyMeasurable
    (measurable_kernelIntegral_of_integrable hKm hf).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c R)] with x hx
  apply enorm_integral_le_truncatedRayMajorant hf.aestronglyMeasurable hC hK₁.aestronglyMeasurable
  have hne : ∀ᵐ z : Vec d, z ≠ x := by
    exact ae_iff.mpr (by simpa only [not_ne_iff, ofPred_eq_eq_singleton] using measure_singleton (μ := volume) x)
  filter_upwards [hne] with z hzx
  by_cases hz : f z = 0
  · simp only [hz, mul_zero, abs_zero, le_refl]
  have hzB := hfB hz
  have hw : x - z ∈ euclideanBall 0 (3 * R) := by
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity), sub_zero]
    exact (vecEuclideanNorm_sub_le_ball_diameter hR hx hzB).trans_lt (by linarith)
  have hexp : (1 : ℝ) - d = -((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    ring
  rw [abs_mul, truncatedRayMajorant, indicator_of_mem hw, hexp,
    Real.rpow_neg (vecEuclideanNorm_nonneg _), Real.rpow_natCast, ← mul_assoc, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hK x hx z hzB hzx.symm) (abs_nonneg _)

/-- The finite derivative's order-one terms are uniformly bounded in (L^p). -/
theorem exists_uniform_eLpNorm_rayRemainders_le {d : ℕ} (hd : 2 ≤ d)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    {c : Vec d} {R : ℝ} (hR : 0 < R) (hθB : tsupport θ ⊆ euclideanBall c R) (i k : Fin d) :
    ∃ C₁ C₂ : ℝ≥0∞, C₁ < ⊤ ∧ C₂ < ⊤ ∧
      ∀ {p : ℝ}, 1 ≤ p → ∀ {f : Vec d → ℝ}, Integrable f →
        Function.support f ⊆ euclideanBall c R → ∀ V : ℝ,
        eLpNorm (kernelIntegral (lowerDisplacementRayKernel θ V i k) f) (ENNReal.ofReal p)
            (volume.restrict (euclideanBall c R)) ≤ C₁ * eLpNorm f (ENNReal.ofReal p) volume ∧
        eLpNorm (kernelIntegral (basePointRayKernel θ V i k) f) (ENNReal.ofReal p)
            (volume.restrict (euclideanBall c R)) ≤ C₂ * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨M₀, hB⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hD : Continuous (rayDensityDerivative θ k) :=
    (hθ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M₁, hM₁⟩ := hD.bounded_above_of_compact_support (hθc.fderiv_apply ℝ (basisVec k))
  have hB₀ := (norm_nonneg _).trans (hB 0)
  have hM₁₀ := (norm_nonneg _).trans (hM₁ 0)
  let B₁ : ℝ := ((d : ℝ) + 1) * (M₀ + 2 * R * M₁) * (2 * R) * (4 * R) ^ (d - 2)
  let B₂ : ℝ := M₁ * (2 * R) ^ 2 * (4 * R) ^ (d - 2)
  let A := eLpNorm (truncatedRayMajorant (d := d) (3 * R)) 1 volume
  have hA : A < ⊤ := by
    simpa only [A, ENNReal.ofReal_one] using
      (memLp_truncatedRayMajorant (show 0 < d by omega) (r := 3 * R) (q := 1)
        (by positivity) zero_lt_one (by rw [mul_one]; linarith)).eLpNorm_lt_top
  refine ⟨ENNReal.ofReal B₁ * A, ENNReal.ofReal B₂ * A, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA, ?_⟩
  intro p hp f hf hfB V
  constructor
  · rw [mul_assoc]
    exact eLpNorm_kernelIntegral_le_of_order_one (C := B₁) hd hR (by dsimp only [B₁]; positivity) hp
      (measurable_lowerDisplacementRayKernel hθ V i k)
      (fun x hx z hz hne => abs_lowerDisplacementRayKernel_le hd hR hB₀ hM₁₀ hθB
        (fun y => by simpa only [Real.norm_eq_abs] using hB y)
        (fun y => by simpa only [Real.norm_eq_abs] using hM₁ y) hx hz hne i) hf hfB
  · rw [mul_assoc]
    exact eLpNorm_kernelIntegral_le_of_order_one (C := B₂) hd hR (by dsimp only [B₂]; positivity) hp
      (measurable_basePointRayKernel hθ V i k)
      (fun x hx z hz hne => abs_basePointRayKernel_le hd hR hM₁₀ hθB i k
        (fun y => by simpa only [Real.norm_eq_abs] using hM₁ y) hx hz hne) hf hfB

end IsotropicDrift.Foundations.DeRham
